# lean-solana-client build.
#
# No C toolchain is involved: the compiler is the prebuilt bootstrap/leanc
# (a 792 KB static binary: the compiler's Lean source in leanc/Leanc, compiled
# by itself), and everything after that is leanc turning Lean into machine
# code. `make verify-seed` checks that the seed reproduces itself from that
# source, and that the C compiler, still in leanc/*.c until it is removed,
# emits the same seed and the same client.

CC      ?= cc
CFLAGS  ?= -O2 -Wall -Wextra -Wno-unused-parameter -Wno-missing-field-initializers
LEANC   := build/leanc
SEED    := bootstrap/leanc
SRC     := $(wildcard leanc/*.c) leanc/leanc.h
LEAN_SRC := $(wildcard rt/*.lean lib/*.lean lib/*/*.lean client/*.lean)
INCLUDE := -I rt -I lib -I client
# No code may be able to fail at run time: the build stops unless every check is proven away, and every
# array index by a proof that Lean's kernel checks (lake build, the CI job "official Lean agrees").
PROVEN  := --proven "" --kernel ""

all: $(LEANC) build/leansol

# The compiler: by default, the checked-in seed.
$(LEANC): $(SEED)
	@mkdir -p build
	cp $(SEED) $@

# The client: Lean in, static x86-64 ELF out.
build/leansol: $(LEANC) $(LEAN_SRC)
	$(LEANC) -v --whole $(PROVEN) $(INCLUDE) -o $@ client/Main.lean

run: build/leansol
	./build/leansol

# The release: build/release/ gets the binary, a versioned tarball of it and the licence, and their SHA-256 sums.
# The tarball is reproducible: the same commit gives the same bytes.
VERSION ?= $(shell git describe --tags --always --dirty)
R := build/release/leansol-$(VERSION)-x86_64-linux
release: build/leansol
	rm -rf build/release && mkdir -p $(R)
	cp build/leansol LICENSE $(R)/
	cp build/leansol build/release/leansol-x86_64-linux
	tar -C build/release --sort=name --owner=0 --group=0 --numeric-owner --mode=go-w --mtime=@0 -c $(notdir $(R)) | gzip -n > $(R).tar.gz
	rm -rf $(R)
	cd build/release && sha256sum leansol-x86_64-linux $(notdir $(R)).tar.gz | tee SHA256SUMS

test: $(LEANC)
	tests/run.sh

# ---- optional: the compiler from its C source ------------------------------

# No libc, no dynamic linker: leanc itself is a static, freestanding binary.
build/leanc-c: $(SRC)
	@mkdir -p build
	$(CC) -std=gnu11 $(CFLAGS) -ffreestanding -fno-stack-protector -fno-builtin -nostdlib -static \
		-o $@ leanc/*.c

# Use the compiler built from C instead of the seed.
from-c: build/leanc-c
	cp build/leanc-c $(LEANC)

# Hosted build with sanitizers, for working on the compiler itself.
build/leanc-debug: $(SRC)
	@mkdir -p build
	$(CC) -std=gnu11 -g -O0 -Wall -Wextra -Wno-unused-parameter -DLEANC_HOSTED -fsanitize=address,undefined \
		-fno-builtin -o $@ leanc/*.c

# ---- the compiler's own source (leanc/Leanc) and the seed ----------------------

LEANC_SRC := $(wildcard leanc/Leanc/*.lean leanc/native/*.lean) rt/Rt.lean
SELF := -I rt -I leanc/native -I leanc

build/leanc-self: $(SEED) $(LEANC_SRC)         # the checked-in compiler compiling its own source
	@mkdir -p build
	$(SEED) $(SELF) -o $@ leanc/native/LeancMain.lean
verify-seed: build/leanc-self build/leanc-c
	cmp build/leanc-self $(SEED)                       # the seed reproduces itself
	build/leanc-c $(SELF) -o build/leanc-from-c leanc/native/LeancMain.lean
	cmp build/leanc-from-c $(SEED)                     # the compiler built here from C emits the seed too
	build/leanc-c $(INCLUDE) -o build/leansol.from-c client/Main.lean
	$(SEED) $(INCLUDE) -o build/leansol.from-seed client/Main.lean
	cmp build/leansol.from-c build/leansol.from-seed   # and both compile the client to the same bytes
update-seed:                                   # after a change to leanc/ or rt/Rt.lean (bootstrap/README.md)
	@mkdir -p build
	$(SEED) $(SELF) -o build/g1 leanc/native/LeancMain.lean
	build/g1 $(SELF) -o build/g2 leanc/native/LeancMain.lean
	build/g2 $(SELF) -o build/g3 leanc/native/LeancMain.lean
	cmp build/g2 build/g3
	cp build/g2 $(SEED)
update-seed-official:                          # when the old seed cannot build the new compiler
	@mkdir -p build
	lake build leanc-official
	.lake/build/bin/leanc-official $(SELF) -o build/g2 leanc/native/LeancMain.lean
	build/g2 $(SELF) -o build/g3 leanc/native/LeancMain.lean
	cmp build/g2 build/g3
	cp build/g2 $(SEED)
ddc:                                           # needs the official toolchain: the seed, rebuilt without the seed
	@mkdir -p build
	lake build leanc-official
	.lake/build/bin/leanc-official $(SELF) -o build/leanc-ddc leanc/native/LeancMain.lean
	cmp build/leanc-ddc $(SEED)

# ---- optional: on-chain programs --------------------------------------------
#
# tests/programs/ holds sBPF programs used as test inputs: programs written
# in Lean and compiled by toly's lean-svm (https://github.com/aeyakovenko/lean-svm,
# Apache-2.0), and two builds of the SPL token programs. This rebuilds the
# lean-svm ones from that repository at a pinned commit, compares them with
# the checked-in files, and checks every file's hash. Needs git and `lake`.
LEAN_SVM := https://github.com/aeyakovenko/lean-svm
LEAN_SVM_COMMIT := 81507bb6f8309b4f20be5dd4ee326ed030079c68

programs:
	@mkdir -p build/programs
	@test -d build/lean-svm || git clone -q $(LEAN_SVM) build/lean-svm
	cd build/lean-svm && git fetch -q && git checkout -q $(LEAN_SVM_COMMIT) && lake build LeanSVM Examples lean-svm
	@for pair in Noop:noop Counter:counter Vault:vault HashCheck:hashcheck Amm:amm \
			BondingCurve:bonding_curve DutchAuction:dutch_auction; do \
		p=$${pair%%:*}; out=$${pair##*:}.so; \
		(cd build/lean-svm && lake exe lean-svm build Examples.$$p Examples.$$p.entrypoint -o ../programs/$$out > /dev/null) && \
		cmp build/programs/$$out tests/programs/$$out && echo "$$out: identical to tests/programs/$$out" || exit 1; \
	done
	cd tests/programs && sha256sum -c SHA256SUMS

# Several tests are checked against Agave itself. tests/oracle is a Rust
# program that runs the same scenarios on Agave's own program runtime
# (through LiteSVM) and prints the same report; the two must agree exactly:
# signatures, results, fees, compute units, logs, addresses, balances.
# It is built twice from one source: against Agave 3.1 (tests/oracle) and
# against Agave 4.3 (tests/oracle-next), which also runs sBPF v3 and checks
# the BLS12-381 signatures and the ZK ElGamal proofs against the libraries
# the validators use.
# Needs a Rust toolchain; not part of `make test`.
P = tests/programs
oracle:
	cargo build --release --quiet --manifest-path tests/oracle/Cargo.toml --target-dir build/oracle
	cargo build --release --quiet --manifest-path tests/oracle-next/Cargo.toml --target-dir build/oracle-next
	awk '/^--- not yet checked against Agave/ {exit} {print}' tests/expected/transaction.txt > build/oracle/transaction-agave.txt
	build/oracle/release/oracle transaction $(P)/sysvar_probe.so $(P)/counter.so | diff - build/oracle/transaction-agave.txt
	awk '/^--- not yet checked against Agave/ {exit} {print}' tests/expected/builtins.txt > build/oracle/builtins-agave.txt
	build/oracle/release/oracle builtins $(P)/counter.so $(P)/noop.so | diff - build/oracle/builtins-agave.txt
	build/oracle-next/release/oracle-next anchor $(P)/anchor_vault.so $(P)/anchor_vault_v3.so | diff - tests/expected/anchor.txt
	build/oracle-next/release/oracle-next versions $(P)/sysvar_probe.so $(P)/sysvar_probe_v1.so $(P)/sysvar_probe_v2.so $(P)/sysvar_probe_v3.so | diff - tests/expected/versions.txt
	build/oracle-next/release/oracle-next bls | diff - tests/expected/bls.txt
	build/oracle-next/release/oracle-next memory $(P)/memory_probe.so | diff - tests/expected/memory.txt
	build/oracle-next/release/oracle-next vote | diff - tests/expected/vote.txt
	build/oracle-next/release/oracle-next zkproof tests/zkproofs.bin | diff - tests/expected/zkproof.txt
	@echo "Agave's runtime and the Lean virtual machine agree on every scenario"

# Optional: the execution model against the fixtures Agave and Firedancer share
# (github.com/firedancer-io/test-vectors, instr/fixtures; see conformance/Conformance.lean).
#   make conformance VECTORS=path/to/test-vectors FEATURES=list-of-every-feature-agave-knows
build/conformance: $(LEANC) $(LEAN_SRC) conformance/Conformance.lean
	$(LEANC) -v --whole $(PROVEN) $(INCLUDE) -o $@ conformance/Conformance.lean

# A program's input before and after it runs in the model: half of comparing a compiled program with its Lean
# source (lean-amm's scripts/refine.sh runs the other half)
build/image: $(LEANC) $(LEAN_SRC) conformance/Image.lean
	$(LEANC) -v --whole $(PROVEN) $(INCLUDE) -o $@ conformance/Image.lean

conformance: build/conformance
	find $(VECTORS)/instr/fixtures -name '*.fix' | sort > build/conformance-list.txt
	build/conformance build/conformance-list.txt $(FEATURES)

# Optional: have the official Lean toolchain type-check every Lean file here
# and re-run the tests under it. Needs `lake` (https://lean-lang.org).
lean-check: $(LEANC)
	lake build
	lake env lean leanc/native/LeancHost.lean
	lake env lean leanc/native/LeancMain.lean
	tests/run.sh --oracle

clean:
	rm -rf build

.PHONY: all run release test from-c verify-seed update-seed update-seed-official ddc programs oracle conformance lean-check clean
