# bootstrap/leanc

A prebuilt `leanc`, checked in so that building this repository needs nothing
but make: `make` copies it to `build/leanc` and uses it to turn the Lean
sources into executables.

It is the compiler's Lean source (`../leanc/Leanc`, with the runtime
`../rt/Rt.lean` and the host `../leanc/native`) compiled by itself: a
792,527-byte static x86-64 Linux binary with no dynamic dependencies. Every
build of the compiler uses one recipe, from the repository root:

    COMPILER -I rt -I leanc/native -I leanc -o OUT leanc/native/LeancMain.lean

## Trusting it

You do not have to. Two checks rebuild it:

    make verify-seed

compiles the source with the seed and requires the seed's own bytes back. Until
the C compiler it was ported from (`../leanc/*.c`) is removed (and while it is
here the compiler does not change), it also builds that compiler with your C
compiler, and requires it to emit the same seed from the same source and the
same client as the seed does. Continuous integration runs this on every push,
with gcc and with clang.

    make ddc

needs the official Lean toolchain (`lake`; see `../lean-toolchain`) and no
seed at all: it builds the same source with official Lean
(`lake build leanc-official`), has that compiler compile the source, and
requires the seed's bytes. The seed therefore holds nothing that is not in the
source: anyone with the official toolchain rebuilds it bit for bit. CI runs
this on every push too.

## Updating it

The seed is a function of `../leanc/` and of `../rt/Rt.lean` (the runtime is
linked into the compiler as into every program). After changing either,
`make verify-seed` fails until the seed is updated, by one of two routes.
Both end in a fixpoint: a compiler that compiles the source to itself.

    make update-seed

builds the new source with the old seed (`g1`), then with `g1` (`g2`) and with
`g2` (`g3`); requires `g2` and `g3` to be equal, and checks in `g2`. It needs
nothing but this repository.

    make update-seed-official

builds the new source with official Lean, then with that compiler (`g2`) and
with `g2` (`g3`); requires `g2` and `g3` to be equal, and checks in `g2`.
Nothing old takes part, so this route always works.

| the change | `make update-seed` | |
|---|---|---|
| the compiler alone, its code generation included | works | |
| bodies of `Rt.lean` alone | works: the old code generator compiles the new runtime | |
| `Rt.lean` or the compiler starts to use a new intrinsic, builtin or language form | fails: `g1` cannot be built | `make update-seed-official` (or two commits: the compiler learns the form and the seed is updated, then the new form is used and the seed updated again) |
| a heap layout or calling convention that the code generator and `Rt.lean` share | would make `g1` a broken compiler that may still run | `make update-seed-official` |

The rule: after a change to `leanc/` or `rt/Rt.lean`, run `make update-seed`;
if it does not build, or `make ddc` then fails, run `make update-seed-official`.
Then `make verify-seed` and `make ddc`, and check in the new seed with the
change.
