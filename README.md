<p align="center"><img src="web/logo.png" width="96" alt="Lean Client"></p>

<h1 align="center">Lean Client</h1>

<p align="center">
  <b>This repository: the Lean Client validator, written in Lean 4, its compiler leanc, and Lean Verify.<br>
  Every array access in the validator is proven in bounds, each proof checked by Lean's kernel in CI.</b>
</p>

<p align="center">
  <a href="https://github.com/MidTermDev/lean-Solana-client/actions/workflows/ci.yml"><img src="https://github.com/MidTermDev/lean-Solana-client/actions/workflows/ci.yml/badge.svg" alt="ci"></a>
</p>

<p align="center">
  <b><a href="https://leanclient.app">leanclient.app</a></b>: the whole project, and a public node running the validator on mainnet · <b><a href="https://leanclient.app/docs">Docs</a></b>
</p>

<p align="center">
  <a href="#install">Install</a> ·
  <a href="#execute-the-chain">Execute the chain</a> ·
  <a href="#verify-your-lean-program">Lean Verify</a> ·
  <a href="#how-it-works">How it works</a> ·
  <a href="#the-lean-you-can-write">The Lean subset</a> ·
  <a href="#checked-against-the-real-lean">Verification</a> ·
  <a href="#numbers">Numbers</a> ·
  <a href="#limits-and-roadmap">Limits</a> ·
  <a href="#funding">Funding</a>
</p>

## The Lean Client project

[Lean Client](https://leanclient.app) is open-source software for Solana, built around Lean 4. It has five parts, in three repositories. Each part, one level deeper: **[leanclient.app/docs](https://leanclient.app/docs)**

| Part | What it is | Code | Open it |
|---|---|---|---|
| **The validator** | A Solana validator client written in Lean 4. A public node runs it on mainnet | [lean-Solana-client](https://github.com/MidTermDev/lean-Solana-client) | [the public node](https://leanclient.app/#node) |
| **The compiler** (`leanc`) | Our own compiler, from a subset of Lean 4 to a Linux program. It builds the validator | [lean-Solana-client, `leanc/`](https://github.com/MidTermDev/lean-Solana-client/tree/main/leanc) | [docs](https://leanclient.app/docs#compiler) |
| **Lean Solana Kit** | For writing Solana programs in Lean: building blocks that come with theorems, and the `lsk` command | [lean-solana-kit](https://github.com/MidTermDev/lean-solana-kit) | [docs](https://leanclient.app/docs#kit) |
| **Lean AMM** | A token exchange and launchpad on Solana mainnet. Its on-chain program is written in Lean | [lean-amm](https://github.com/MidTermDev/lean-amm) | [amm.leanclient.app](https://amm.leanclient.app) |
| **Lean Verify** | Verified builds for Solana programs written in Lean | [lean-Solana-client, `verify/`](https://github.com/MidTermDev/lean-Solana-client/tree/main/verify) | [leanclient.app/verify](https://leanclient.app/verify) |

**You are here:** the validator, the compiler and Lean Verify (and the site, in [`web/`](web)).

The kit and Lean AMM build on [lean-svm](https://github.com/aeyakovenko/lean-svm), Anatoly Yakovenko's Lean-to-sBPF compiler. Proofs and verified builds are not an audit.

Inspired by toly's remark that a Lean Solana client would be easy once you have your own dependency-free Lean compiler and a raw futex for IPC. This repository takes that literally:

| the idea | what is in this repo |
|---|---|
| a Solana client in Lean | `client/` — a node that follows mainnet (gossip, blocks, execution) and has voted, written in **Lean 4** |
| its own dependency-free Lean → machine compiler | `leanc/` — **Lean 4 in, static x86-64 ELF out**. No LLVM, no C backend, no assembler, no linker, no libc |
| a raw futex for IPC | `lib/Ipc.lean` — lock-free rings in shared memory; the only kernel object is **one futex word** |

And since toly then published [lean-svm](https://github.com/aeyakovenko/lean-svm), which compiles Lean into on-chain programs, there is a fourth piece: an **sBPF virtual machine** (`lib/Solana/Sbpf.lean`), also in Lean, that runs those programs, including the ones that call the real SPL token programs, and runs Rust programs built with Anchor too. Lean on both sides of the bytecode.

<p align="center">
  <img src="docs/dashboard.svg" alt="The client's dashboard after 45 seconds on mainnet: 4,005 nodes discovered, 40,119 signatures verified, 0 bad" width="860">
</p>

<p align="center"><sub>A real run: 45 seconds after start on mainnet-beta. Every number on that screen comes from records whose Ed25519 signature was checked by code in this repo.</sub></p>

## What it does

Run with no arguments, `leansol` is a **gossip client**, the kind of node Solana calls a *spy*. Run it and it will

1. resolve an entrypoint with its own DNS resolver and ask it for the cluster's shred version,
2. generate an identity, bind a UDP socket and start sending signed pull requests,
3. answer the ping challenges peers send back, proving it owns its address,
4. receive the cluster's replicated data store (who the nodes are, what they run, which snapshots they hold),
5. **check the Ed25519 signature on every single record** before believing it,
6. draw what it has learned.

All of it — SHA-256, SHA-512, Ed25519, the bloom filters, the wire formats, the hash tables, the DNS query, the terminal UI, the memory allocator underneath — is Lean, compiled to machine code by the compiler in `leanc/`.

It **executes the chain**: from a snapshot of mainnet it runs block after block and arrives at the bank hashes their leaders signed, tens of thousands in a row, through the turn of an epoch (see [Replay](#replay) and [Execute the chain](#execute-the-chain)); it **verifies real blocks** and follows the chain (see [Verify blocks](#verify-blocks)), **loads the chain's state** from a snapshot, checking every account (see [Hold the state](#hold-the-state)), **runs on-chain programs** locally with `leansol run`, and applies whole signed **transactions** with `leansol tx`: see [Run on-chain programs](#run-on-chain-programs).

**Where it stands:** it has voted on mainnet. What the public node is doing right now is on [leanclient.app](https://leanclient.app/#node). See [Limits and roadmap](#limits-and-roadmap) for exactly where the line is.

## Install

**Just run it.** Every release ships the client as a single static binary (Linux, x86-64):

```sh
curl -LO https://github.com/MidTermDev/lean-Solana-client/releases/latest/download/leansol-x86_64-linux
chmod +x leansol-x86_64-linux
./leansol-x86_64-linux        # joins mainnet-beta gossip
```

**Or build it.** You need Linux on x86-64, git and GNU make. No C compiler, no Lean installation, nothing else:

```sh
git clone https://github.com/MidTermDev/lean-Solana-client
cd lean-Solana-client
make              # Lean source in, ELF out: build/leansol
make test         # the test suite: every test compiled by leanc and checked against its expected output, and the compiler's own messages
./build/leansol   # joins mainnet-beta gossip
```

Optional extras: `make lean-check` and `make ddc` need [elan](https://github.com/leanprover/elan) (it fetches Lean
4.36.0), `make oracle` needs Rust (cargo). `make release` packs `build/leansol` into
`build/release/` as a versioned tarball with SHA-256 sums.

Within a few seconds you should see nodes pouring in. `ctrl-c` quits. `--cluster testnet` and `--cluster devnet` work the same way.

```
usage: leansol [options]
  --cluster NAME      mainnet (default), testnet or devnet
  --entrypoint HOST   gossip entrypoint to join through (host or host:port; repeatable)
  --port N            UDP port to bind (default: chosen by the kernel)
  --tiles N           number of signature-verification processes (default 4, max 16)
  --fanout N          peers pulled from every 200 ms, besides entrypoints (default 12)
  --duration SECONDS  exit after this long (default: run until interrupted)
  --plain             one status line per second instead of the dashboard
  --identity FILE     keep the node's key in FILE so its identity survives restarts
                      (created on first use; default: a fresh identity every run)
  --json              print everything learned as one JSON document on exit
                      (status lines go to stderr; runs 30 s unless --duration is given)
  --json-file PATH    rewrite PATH with that JSON document every 5 seconds
  --tvu-port N        receive every block: advertise UDP port N for shreds and listen on it.
                      Both it and --port must be reachable from the internet (validators ping the
                      gossip port before they believe a node exists); they may be the same port.
  --follow-tiles N    processes that assemble and verify the blocks received that way (default 6)
  --state DIR         a store loaded by `leansol snapshot`: the stakes in its manifest give the
                      leader schedule, and each block must then be signed by its slot's leader
  --spool DIR         save every block verified that way in DIR, for `leansol replay --live` to execute
  --tpu-port N        take transactions over QUIC on UDP port N (named in gossip, for wallets and RPC
                      nodes to send to the leaders ahead), and pass those valid on their own to the
                      executor (--transactions), for the blocks this node leads
  --transactions FILE pass them in a ring kept in FILE (best in /dev/shm), which
                      `leansol replay --live --transactions FILE` takes them from
  --block-interval S  without a shred port: fetch a recent block from validators and verify it every S seconds
                      (default 5; 0 = never)
  --metrics [IP:]PORT serve Prometheus metrics at /metrics and the JSON at /nodes.json
                      (binds 127.0.0.1 unless an IP is given; 0.0.0.0 for all interfaces)
  --help              this text

       leansol run PROGRAM.so [options]   execute an on-chain program locally
                                          (see `leansol run --help`)
       leansol tx TRANSACTION [options]   apply a signed transaction to accounts, locally
                                          (see `leansol tx --help`)
       leansol block [SLOT] [options]     fetch a block from the cluster and verify it
                                          (see `leansol block --help`)
       leansol snapshot [options]         load the chain's state from a snapshot, verifying it
       leansol account ADDRESS            look an account up in the loaded state
                                          (see `leansol snapshot --help`)
       leansol replay [options]           execute blocks against the loaded state and compare
                                          bank hashes; with --live, follow the chain
                                          (see `leansol replay --help`)
```

Piped or redirected, it switches to log lines automatically:

```console
$ ./build/leansol --duration 5 | cat
[00:00:01] nodes=157 tip=474244559 verified=882 bad=0 malformed=0 stored=313 sig/s=882 rx=168967B/s pulls=29 pongs=10
[00:00:02] nodes=606 tip=474244559 verified=1872 bad=0 malformed=0 stored=1129 sig/s=990 rx=192508B/s pulls=83 pongs=37
[00:00:03] nodes=1263 tip=474244559 verified=2690 bad=0 malformed=0 stored=2387 sig/s=818 rx=155928B/s pulls=137 pongs=66
...
```

It needs outbound UDP, and outbound TCP to the entrypoint's gossip port (8001) for the initial "what is my address" request. Nothing has to be opened inbound: peers reply to the address your requests come from.

Other targets:

```sh
make test         # compile and run the test suite with leanc
make verify-seed  # optional: the compiler rebuilds itself from its source, byte for byte
make ddc          # optional: the official Lean toolchain alone rebuilds the compiler, byte for byte
make lean-check   # optional: type-check everything with the official Lean toolchain too
```

## Use the data

The dashboard is for people. For everything else there are three machine-readable outputs, all describing the same thing: the cluster as this node has verified it.

**A JSON snapshot.** Listen for a while, print one document, exit:

```console
$ ./build/leansol --json --duration 20 > cluster.json
$ jq -c .clients cluster.json
{"Agave":2232,"Jito":854,"AgaveBam":352,"Firedancer":150,"HarmonicAgave":101,"HarmonicFiredancer":49,"FireBAM":21,"other":17,"Rakurai":12,"Raiku":4,"Frankendancer":1}
$ jq '.nodes[0]' cluster.json
{
  "identity": "HBNYZTJWrCjjm38MR1c5vpua1E2w1GPiKL9QhKsVgHaN",
  "gossip": "37.72.171.250:8000",
  "client": "Agave",
  "clientId": 3,
  "version": "4.4.1",
  "shredVersion": 50093,
  "wallclockMs": 1795719432671,
  "snapshotSlot": 474237159
}
$ jq -r '.nodes[] | select(.client == "Firedancer") | .identity' cluster.json | head -3
PKb1GJrwtu1zuCQNS8SwPUwowSDbBbvPGsHj7ynTB9y
VQwCCSfW3o5NDx7n5FBr9SoYiLXVgetstHvaWBvv2YH
4Ha5nncB2reFpQW6SEjbEAfrbXHp3crCeUz5u7zSRBYa
```

The document has the summary (`nodeCount`, `tipSlot`, `signaturesVerified`, …), the `clients` and `versions` breakdowns ordered by popularity, and one entry per node. Twenty seconds finds most of mainnet; a minute finds essentially all of it.

**A file that stays fresh.** For a long-running node, `--json-file cluster.json` rewrites the same document every 5 seconds. The write is atomic (temporary file, then `rename`), so readers never see half a file.

**Prometheus metrics and JSON over HTTP.** `--metrics 9184` adds a small HTTP server:

```console
$ ./build/leansol --metrics 9184 &
$ curl -s localhost:9184/metrics | grep -E '^leansol_(nodes |tip_slot|signatures|nodes_by_client)'
leansol_nodes 3793
leansol_tip_slot 474256571
leansol_signatures_verified_total 16286
leansol_signatures_bad_total 0
leansol_nodes_by_client{client="Agave"} 2232
leansol_nodes_by_client{client="Jito"} 854
leansol_nodes_by_client{client="AgaveBam"} 352
leansol_nodes_by_client{client="Firedancer"} 150
...
$ curl -s localhost:9184/nodes.json | jq .nodeCount
3793
```

| path | what |
|---|---|
| `/metrics` | Prometheus text format: counters, the chain tip, `leansol_nodes_by_client{client=…}`, `leansol_nodes_by_version{version=…}`, `leansol_records_total{type=…}` |
| `/summary.json` | totals and the client/version breakdown: a kilobyte or so, cheap to poll |
| `/nodes.json` | the same plus every node: the document `--json` prints, generated on request |
| `/programs.json` | with `--state`, where `leansol replay --live` on the same state spends its workers' time, by program (rewritten each minute): calls, compute units, time split into hot (machine code already translated) and cold (runs translated as they first ran) |

It listens on `127.0.0.1` unless you say otherwise (`--metrics 0.0.0.0:9184`). There is no authentication or TLS, so put it behind something if you expose it. A scrape config is one line: `- targets: ['localhost:9184']`.

### Run a public node

The node behind [leanclient.app](https://leanclient.app) is this binary under systemd, with a key file so it keeps its identity across restarts:

```sh
leansol --plain --identity identity.key --port 8001 --tiles 2 --fanout 3 --metrics 0.0.0.0:9184
```

[`deploy/leansol.service`](deploy/leansol.service) is the unit file, and [`web/`](web/) is the site: its pages, and two small functions, one of which fetches `/summary.json` from the node and lets a CDN cache it, so any number of visitors costs the node one request every couple of seconds. Responses carry `Cache-Control` and CORS headers for that purpose.

Like everything else here, the server is Lean: `socket`, `listen`, `accept` by syscall number, an HTTP request parser of a dozen lines, and a tile of its own that reads the shared pages without disturbing the others.

## Verify blocks

The node does not only listen to gossip. Given a reachable port it [follows the chain](#follow-the-chain), receiving and verifying every block; without one it fetches a block from validators every few seconds and checks that. `leansol block` does the same for one block, on request:

```console
$ ./build/leansol block
slot         474318686 (the cluster is at 474318710)
asking       24 of 3150 validators with a repair address; 4026 keys could be the leader
fetched      416 shreds in 1892 ms · 569 requests · 21 validators answered · 21 pings answered
leader       AEHqTB2RtJjegsR2ePjvoJSm6AA5pnYKWVbcsn6kqTBD
parent       slot 474318685, blockhash CS1RSgGcd3av6JJ4SZqWjMsF2ovKcT7FWvVwbT36jhYC
shreds       416 in 13 sets: every Merkle path valid, every set signed by the leader and chained to the one before, the first to the parent block
entries      297 (1 ticks) · 298,170 bytes
history      297 hashes recomputed: the chain is unbroken
transactions 302 · 328 signatures, all valid
blockhash    BeY3dkUgp2kP9gzLDRkoKbYkeQRSdX5yco9C9tQgiAu3
bank hash    6JhQqAHwm78zBgAqDzbJUX4YaWCtPoU1CXNX4xLkGQB4 (as the leader computed it; not recomputed here)
produced by  agave/4.4.1 (src:aab2c913; feat:9fd5a0b5, client:JitoLabs)
verified     in 879 ms
```

A block does not travel as a block. The leader cuts it into **shreds** of about a kilobyte, one UDP packet each, and for every 32 of them adds 32 more computed from them, so that any 32 of the 64 rebuild the rest. The 64 are the leaves of a Merkle tree whose root the leader signs: one shred, on its own, proves it came from the leader. Each set of 64 also names the root of the set before it, which chains a block's sets together and each block to its parent.

What is checked, in [`lib/Solana/Block.lean`](lib/Solana/Block.lean):

1. **Every shred's Merkle path** leads to a root, and shreds of the same set agree on it.
2. **Each root is signed** by the same key, the slot's leader.
3. **Each set follows the one before**, and the first follows the last set of the parent block.
4. **The shreds' data, joined in order, parses** as entries and block markers: a header naming the parent, a footer with the leader's bank hash and the software that produced the block.
5. **The proof of history is unbroken**: every entry's hash is the previous one hashed the stated number of times, with the entry's transaction signatures mixed in, starting from the parent's blockhash.
6. **Every signature of every transaction** verifies.

The shreds come over the **repair protocol** ([`lib/Solana/Repair.lean`](lib/Solana/Repair.lean)): a small signed request for one shred of one slot, answered with that shred, after the validator has pinged us and received the hash of its token signed back. Repair is how nodes fill gaps; here it is how a node behind a firewall, to which nobody can send anything unasked, gets whole blocks: about 1.3 requests per shred, spread over two dozen validators. A node with no reachable port works this way all the time: it *samples* blocks, one every `--block-interval` seconds (5 by default).

**It answers others' requests too.** With `--spool`, the node names its gossip port as its repair address (contact-info socket 4): requests share the port with gossip and shreds, since each kind has an exact size and a number past gossip's, and go to a repair tile ([`client/RepairTile.lean`](client/RepairTile.lean)). It answers from the blocks it has verified and saved, as Agave does: a request must be meant for this node, made within ten minutes and signed; its sender must have answered a ping from this node, from the same address, within 21 minutes; at most 12 MB a second goes out. It serves a shred by index (kind 8), a slot's last shred (9), the last shred of a slot and of each of its ancestors (10), and, for a block named by its id, its parent and number of sets with a proof that leads to the id, one set's root with its proof, or one of its shreds (12 to 14). On mainnet the node answered about a thousand requests in its first minute.

**And passes shreds on.** For every shred it accepts as the leader's, the follow tile finds the node's place in the shred's tree and, if it is among the first 201, sends the shred on to the nodes that place gives it, as Agave does: the root to the next 200, node *k* of those to every 200th after it, the unstaked drawn uniformly after the staked, with the slot's last sets re-signed. The weighted draws use a Fenwick tree (`Turbine.weighted`), so a staked node can ask on every shred; a node without stake comes after all 650 staked ones and never has anyone to send to, which is how Agave sees it too. Shreds that came by repair are never passed on. Not done yet: passing on coding shreds that arrive after their block is whole, and shreds rebuilt from coding shreds.

Mainnet taught this code two things its sources did not: blocks now carry **markers** between their entries (the footer is where the bank hash comes from), and about half of all transactions use a newer **v1 layout** with the message first and the signatures last. Both are parsed; v1 transactions are verified in blocks but `leansol tx` does not execute them yet.

`leansol block --save FILE` keeps a block, and `--file FILE` verifies one with no network. [`tests/block.lean`](tests/block.lean) does that with a block of mainnet (slot 474,319,150: 320 shreds, 183 transactions) and then damages it eight ways, each of which must be caught by the check meant for it:

```console
a byte of shred 7 changed: shred 7 does not belong to its set
the signature on shred 64 changed: the set starting at shred 64 is not signed by the leader
shreds 3 and 4 swapped: shred 3 is malformed or out of place
the last shred missing: the last shred does not end the slot
the leader unknown: the set starting at shred 0 is not signed by any known node
another block's hash as parent: proof of history breaks at entry 0
another block's last set as parent: the block's first set does not follow the last set of its parent block
```

## Follow the chain

With `--tvu-port` the node stops asking for blocks and receives all of them. The public node does:

| in its first 250 seconds on mainnet | |
|---|---|
| blocks received, assembled and verified | 1,152 (every slot of the period but one) |
| failed a check | 0 |
| linked to their parent block | 1,148 |
| transactions in them, signatures verified | 320,977 and 363,556 |
| shreds received | 922,159, of which 322,892 were duplicates |
| data shreds rebuilt from coding shreds | 177,698 of 455,008 (39%) |
| slots completed by asking for the last few shreds | 120 |

Validators relay each block's shreds to one another in a tree, **turbine**: the leader sends a shred to one node, which sends it to 200 more, and so on. A node gets into everyone's tree by naming a port for shreds in its gossip contact info. Two things about that are not in any document I found, only in the code:

- **A node must push its own contact info.** Validators no longer learn about a node from the pull requests it sends; this client had been listening to gossip for a day without any validator knowing it existed.
- **And it must be reachable.** Before a validator believes a pushed contact info, it pings the gossip address the record names and waits for the signed answer. A node behind a firewall that only talks outward is invisible.

Gossip and shreds can share one port (a gossip message starts with its kind, 0 to 5; a shred starts with a signature and has one of two exact sizes), so one open UDP port is enough.

What arrives is not a tidy stream. A node with no stake sits wherever each sender happens to place it, so it receives some shreds three times and about 40% of data shreds not at all. That is what the coding shreds are for:

- **Each shred is checked alone:** its Merkle path must lead to a root signed by the slot's leader. The receive tile computes the root; the first shred of each set costs one signature check.
- **Sets are rebuilt** ([`lib/Crypto/ReedSolomon.lean`](lib/Crypto/ReedSolomon.lean)): when a slot is ending and a set of 32 is missing data shreds, any 32 of its 64 shreds give the rest back, by inverting a 32 × 32 matrix over the field of 256 elements. A rebuilt shred is not taken on trust: the rebuilt set must hash to the Merkle root the leader signed. The tree's left half is recomputed from the data shreds; the hash of the right half is the last step of every data shred's own path, so the missing coding shreds never have to be recomputed.
- **What cannot be rebuilt is asked for:** a slot still incomplete a couple of seconds after it ended gets its missing shreds by repair.
- **Blocks are checked as they complete, and linked when both ends are known.** Slots are spread over several tiles (`--follow-tiles`), so a block is often verified before its parent. Each verified block leaves in a small shared table what its child needs (blockhash, last Merkle root) and what it needs from its parent (the root its first set names, its first entry's hash); whichever of the two is verified second checks the link.

[`tests/erasure.lean`](tests/erasure.lean) takes one set of shreds from mainnet, as received, removes up to 25 of its 32 data shreds, and requires the rebuilt ones to equal the leader's byte for byte, Merkle paths included.

It costs about six cores and 36 Mbit/s of inbound traffic, continuously.

**Whose slot it is.** Without anything else, the leader of a slot is *whichever node known from gossip* signed its shreds. Given state loaded from a snapshot (`--state`), the node computes the [leader schedule](#the-leader-schedule) from the stakes in it and accepts only the signature of the validator whose slot it is. **What this still does not establish:** the bank hash in each block is read, not recomputed, and no block is executed. Receiving and verifying every block and replaying it are different things, and this is the first.

## Hold the state

Blocks say what changed. To replay them a node needs what they changed: every account, as of some slot. Validators publish that as a **snapshot**, and `leansol snapshot` loads one, from a file or straight from a validator, checking it as it goes:

```console
$ ./build/leansol snapshot --from 127.0.0.1:8899 --accounts state
snapshot     snapshot-1200-9r67SHZcBSFAZhBiAw2cgPsB5TsArx9nHqasU2regDhs.tar.zst · 386,729 bytes · from 127.0.0.1:8899
slot         1200 · block height 1,200 · epoch 18
bank hash    HT3c3xPs5BFiYvjFaPWfuvt7LjgDmninabeSgvMQwTy9
blockhash    BU1kXYGZFfCv3EsCMFCeN2yGtXknh6Lp3bZDhMybTCDV (301 recent ones kept)
supply       503,000,582.023076742 SOL
account data 1,585,787 bytes
stakes       1 vote accounts, 1 delegations · recorded for epochs 17, 15, 16, 19, 18
             this epoch: 1 validators with stake, 1,000,062.021357584 SOL in all
accounts     304 in 10 files · 298 addresses · 298 hold lamports, 0 are closed
             6 were older versions of an account that appears again, and were dropped
lattice hash 9r67SHZcBSFAZhBiAw2cgPsB5TsArx9nHqasU2regDhs, from every account
             = the manifest's, all 2048 bytes
             = the hash the snapshot is named after
lamports     503,000,582.023076742 SOL in the accounts = the supply the manifest records
data         1,585,787 bytes = the manifest's count
store        state: 16 shards, 1,778,248 bytes
result       verified and stored in 0.0 s

$ ./build/leansol account TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA --accounts state
address      TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA
lamports     1141440 (0.001141440 SOL)
owner        BPFLoaderUpgradeab1e11111111111111111111111
executable   true
```

That one is from a local test validator (Agave 3.1), small enough to show whole; what the store returns was compared with what the validator's own RPC says. **Mainnet** is the same command and a longer wait:

```console
$ ./build/leansol snapshot --url http://45.154.33.14:8899/snapshot-474362232-5Wb5NHFQgWuq5T6FSs8WbeSD5qpQ4qahvZx6hjEVN36j.tar.zst --accounts state
snapshot     snapshot-474362232-5Wb5NHFQgWuq5T6FSs8WbeSD5qpQ4qahvZx6hjEVN36j.tar.zst · 126.6 GiB · from 45.154.33.14:8899
announced    96 validators in gossip announce this snapshot, slot and hash; none announces another for the slot
slot         474362232 · block height 452,375,000 · epoch 1098
bank hash    CVT3U37SYMvWgyLEqXQA2FfmPjvcNKJeWmA9iba5viVM
supply       638,285,688.317295198 SOL
account data 334.4 GiB
stakes       6,814 vote accounts, 1,346,191 delegations · recorded for epochs 1095, 1096, 1097, 1098, 1099
             this epoch: 659 validators with stake, 423,386,445.612443543 SOL in all
accounts     1,245,863,525 in 257,823 files · 1,241,627,230 addresses · 1,236,378,425 hold lamports, 5,248,805 are closed
             4,236,295 were older versions of an account that appears again, and were dropped
lattice hash 5Wb5NHFQgWuq5T6FSs8WbeSD5qpQ4qahvZx6hjEVN36j, from every account
             = the manifest's, all 2048 bytes
             = the hash the snapshot is named after
lamports     638,285,688.317295198 SOL in the accounts = the supply the manifest records
data         359,152,779,853 bytes = the manifest's count
store        state: 16 shards, 208.2 GiB
result       verified and stored in 5385.4 s
```

One and a quarter billion accounts, every one hashed, in an hour and a half (the download, at 24 MiB/s, set the pace); half a terabyte unpacked, never on disk as such. Lookups in the result take a millisecond or two, and accounts that do not change (the token program, the vote program) are identical to what a public RPC returns today.

**What is checked.** A snapshot is named after a hash, and that hash is not a hash of the file. Solana summarises all of its state in a *lattice hash*: every account is hashed, with BLAKE3, to 2048 bytes, read as 1024 sixteen-bit numbers, and the state's hash is the sum of all of them. The snapshot's name is the BLAKE3 checksum of that sum; validators announce the same value in gossip. So the check is the real one: hash every account, add them up, and compare. One bit of one account, one lamport, one owner, one account missing: the sum is different ([`tests/snapshot.lean`](tests/snapshot.lean) tries each). The lamports must also add up to the supply the manifest records.

It is a check against the *name*. Whether the name is the chain's is a different question: with a node of ours running, the loader reports how many validators announce that slot and hash in gossip, and `leansol snapshot --find` lists what is on offer:

```console
$ ./build/leansol snapshot --find
2918 validators announce a full snapshot in gossip: 299 different ones. The chain is at slot 474359932.
Those that some validator offers over HTTP, newest first:

slot 474337214 (22,718 slots ago) · hash HL4vErNnysMfUviq17KiXe62HNDxig3HgP85NTFCP19B · announced by 141 validators
    45.154.33.14:8899 serves it, 126.6 GiB:
      leansol snapshot --url http://45.154.33.14:8899/snapshot-474337214-HL4vErNnysMfUviq17KiXe62HNDxig3HgP85NTFCP19B.tar.zst
    5.187.38.41:8899 serves it, 109.1 GiB:
      ...
slot 474287194 (72,738 slots ago) · hash CWh1AVAJusM4A79RCBfKToVPQxA29GzKPVu9JhVHmv26 · announced by 1389 validators
```

(Two archives of one snapshot differ in size because each validator compresses its own; the hash is of the accounts, so it is the same.) A count of validators is not stake, and stake is in the state being downloaded, so this is corroboration, not proof. The proof comes with replay: blocks built on a wrong state do not produce the bank hashes their leaders signed.

**How.** Nothing is stored that is not needed, and the archive never touches the disk:

    bytes → Zstandard → tar → accounts → one of several processes, by address

- **Zstandard** ([`lib/Encoding/Zstd.lean`](lib/Encoding/Zstd.lean)), from the format's specification: Huffman-coded literals, the three FSE-coded sequence tables, repeat offsets, windows up to 128 MiB, any number of frames. It is a stream: feed it bytes in pieces of any size. [`tests/zstd.lean`](tests/zstd.lean) decodes files compressed by the reference `zstd` at settings chosen to reach every corner of the format, and requires the originals back byte for byte; damaged streams are refused or decoded to garbage, never a crash. (Frame checksums are skipped: the accounts are checked by something much stronger.) About 320 MB/s of output on snapshot-like data.
- **tar** ([`lib/Encoding/Tar.lean`](lib/Encoding/Tar.lean)): headers with their checksums, and GNU's binary sizes, since an account file can exceed the 8 GiB that octal digits can say.
- **The manifest** ([`lib/Solana/Snapshot.lean`](lib/Solana/Snapshot.lean)): the bank as Agave serialises it. From it come the slot, the bank hash, the blockhash queue, the supply, the epoch schedule, the lattice hash, and the stakes of the epochs around the snapshot, which are what a leader schedule is computed from.
- **Account files**: named for the slot they were written in. An account can appear in several, and the newest slot wins; an account whose newest version holds no lamports is closed and counts for nothing, but must still displace its older self.
- **BLAKE3** ([`lib/Crypto/Blake3.lean`](lib/Crypto/Blake3.lean)), with its extendable output, against the official test vectors; and the lattice hash ([`lib/Solana/LtHash.lean`](lib/Solana/LtHash.lean)), which adds four of the 1024 numbers at a time in one 64-bit word.
- **The store** ([`lib/Solana/Accounts.lean`](lib/Solana/Accounts.lean)): a directory of shards, one per worker process, chosen by address, so the processes never share anything. A shard is an append-only log of accounts (an 88-byte header and the data, each) and a hash index of 16-byte entries: eight bytes of the address and a position in the log. Eight bytes are not the address, so a lookup confirms it in the log; entries are placed by a hash with a random seed, so nobody can mint addresses that pile up in one spot. When a newer version of an account arrives, its worker reads the old one back from the log, takes its lattice hash out of the sum, and adds the new one: the sum is right at every moment, in whatever order the files come.

**Making it fit.** The first attempt at mainnet was stopped after a minute: at 397 bytes an account, a billion and a quarter of them needed 480 GiB, and the disk had 417. Measuring the 19 million accounts already filed showed where the bytes were: account data is mostly zeros (half of all accounts are 165-byte token accounts, more than half zero), and 99.9% of accounts carry the same rent epoch, "never". So the log writes runs of zeros as counts, which shrinks account data to a third, and stores a rent epoch only for the few accounts that have one: 186 bytes an account, 208 GiB of log and 32 GiB of index for all of mainnet.

A connection that drops is resumed. A validator's file server ignores requests for the rest of a file and starts over, so then the part already processed is read again and thrown away.

Three million synthetic accounts (3.65 GB unpacked, with duplicates, closed accounts and one of 10 MiB) load and verify in 20 seconds with 16 workers, about 150,000 accounts a second; the result is the same for any number of workers. On mainnet's snapshot the same pipeline ran at about 230,000 accounts a second. The reader is the limit: one process decompresses and routes, the workers hash.

### The leader schedule

Which validator produces which slot is not announced anywhere; every node computes it, from stake. The validators with stake are put in order, and a ChaCha20 generator seeded with the epoch's number draws one of them, in proportion to stake, for each run of four slots. The stakes that count are in the snapshot's manifest, for the epochs around it.

[`lib/Solana/LeaderSchedule.lean`](lib/Solana/LeaderSchedule.lean) does this, and [`tests/schedule.lean`](tests/schedule.lean) holds it to Agave's own test vectors: the generator's numbers, the weighted picks, whole schedules, and long ones over 65,536 validators of equal stake, where only the tie-break decides. On mainnet, the schedule computed from the snapshot's stakes named the same leader as a public RPC's `getSlotLeaders` for 4,000 slots out of 4,000.

A node started with `--state DIR` computes the schedule once (15 ms for an epoch of 432,000 slots) and from then on a block is only as good as the signature of the validator whose slot it is. The public node runs this way.

The stakes in a snapshot reach one epoch past it. To know the schedule after that, the node has to have applied the blocks in between: that is [replay](#replay).

## Replay

Holding the state and receiving the blocks, the remaining step is to apply one to the other: execute every transaction of a block against the accounts and arrive at the state the rest of the network arrived at. There is one test of that, and it is all or nothing. Each block's footer carries its **bank hash**: the hash of the parent's bank hash, the number of signatures, the blockhash, and the lattice hash of *every account on the chain* after the block. The leader signed its shreds over it. One lamport wrong in one account, one byte of one program's data, and the hash is different.

```console
$ ./build/leansol replay --state state --blocks blocks --count 600
state        slot 474737382, bank hash C93nGyi4o4x5PELvCsSGcdEoWjNe3CEG6j3B7m4whowH
slot 474737383: 176 transactions (53 failed), 185 signatures, 7,027,157 compute units, 1124 accounts changed (654 vote accounts by the footer), fees 2406751 · 467 ms
  bank hash  AXUjPc9sjjHJb8RTpdyGx1tq3zFX2oi9d7xCi7EUmBzR
  the block's AXUjPc9sjjHJb8RTpdyGx1tq3zFX2oi9d7xCi7EUmBzR  MATCH · signatures valid
slot 474737384: 221 transactions (62 failed), 253 signatures, 10,486,906 compute units, 1306 accounts changed (654 vote accounts by the footer), fees 3790758 · 487 ms
  bank hash  6yZWUJZe1577TP5bEQqcs5EBtNE5ff4L16jmcVofNAYo
  the block's 6yZWUJZe1577TP5bEQqcs5EBtNE5ff4L16jmcVofNAYo  MATCH · signatures valid
...
slot 474737982: 395 transactions (222 failed), 417 signatures, 11,940,463 compute units, 1279 accounts changed (654 vote accounts by the footer), fees 6692107 · 181 ms
  bank hash  HPPue9TjkLUtRTndSwMEDFkABy3uEqj1Xn4Yujd3vAoH
  the block's HPPue9TjkLUtRTndSwMEDFkABy3uEqj1Xn4Yujd3vAoH  MATCH · signatures valid
signatures   179,160 checked in 3 processes, 0 did not verify
```

Those are the 600 mainnet blocks after the snapshot, two minutes of the chain: 162,785 transactions, 6.3 billion compute units of other people's programs (Jupiter, Raydium, Orca, pump, the token programs, zero-knowledge verifiers, passkey wallets, hand-written assembly), every one of them run by a virtual machine written in Lean, and **600 bank hashes out of 600** equal to the ones mainnet's leaders signed. Each depends on the one before it, so the last one vouches for all of it: 788,079 account changes, none of them off by a lamport or a byte. (An earlier snapshot's 600 blocks, 204,532 transactions, matched the same way; the store has since been replaced by a newer one.)

**Faster than the chain.** The 600 blocks, which the chain made in 120 seconds, replay in about 65: 0.11 seconds a block, with every signature checked (179,160 of them, in three other processes, beside the execution, which does not depend on them). It was 1.2 seconds a block, signatures unchecked, when the hashes first matched. Two things took it from there. The compiler learned to keep a loop's busiest values in registers, to store into an array where it lies, and to emit **AVX-512**, with which the lattice hash runs BLAKE3 sixteen blocks at a time (see [How it works](#how-it-works)): 0.2 seconds a block, the chain's own pace. Then **programs began to run as machine code**: a program is translated from sBPF into x86-64, a run at a time as it executes, by a translator written in Lean, and the interpreter, which spends about sixty machine instructions on each of a program's, is left with what is unusual (see [Programs as machine code](#programs-as-machine-code)). Around those two: the virtual machine decodes a program once; accounts a block touches are kept in memory with what each adds to the lattice hash; an account a program did not change is recognised where it lies in the program's memory, not copied out and compared; arithmetic modulo a 256-bit prime works in 64-bit words with whole products; the pairing's last step uses the field's symmetries instead of three thousand squarings; SHA-256 is the processor's own instructions; and "is this address on the curve?", asked for every derived address, is a Jacobi symbol worked out once and remembered. The first blocks of a run are slower than the rest (the first takes most of a second) while the programs in use are read in and translated. And the margin, though real, is not large: a block several times fuller than these would still take longer than the chain gave it.

What a block does, beyond its transactions, each part of which had to be exactly right for the hash to match:

- **Before the transactions**: the parent's bank hash joins the `SlotHashes` sysvar, and the clock moves to the slot.
- **The transactions**, in order, each through [the bank](#whole-transactions): fee, nonce, compute budget, instructions, rent, commit or roll back. Mainnet turned out to need a few things the bank did not have: the **version 1 transaction layout** (four in ten transactions; the budget is in the message, the priority fee is a sum rather than a price), programs deployed with the **older loader**, the instruction data's address in the second register (hand-written programs read it), and the Keccak-256, BLAKE3, secp256k1-recovery and curve25519 system calls ([`lib/Crypto/Keccak.lean`](lib/Crypto/Keccak.lean), [`lib/Crypto/Secp256k1.lean`](lib/Crypto/Secp256k1.lean)). Then, block by block, what zero-knowledge programs and wallets use: the **Poseidon** hash, whose several thousand constants are generated rather than stored ([`lib/Crypto/Poseidon.lean`](lib/Crypto/Poseidon.lean)); the **alt_bn128** curve with its pairing, enough to verify a Groth16 proof, and its points in compressed form ([`lib/Crypto/Bn254.lean`](lib/Crypto/Bn254.lean)); the programs that check **secp256k1** and **secp256r1** (passkey) signatures before a transaction runs ([`lib/Crypto/P256.lean`](lib/Crypto/P256.lean)); programs of the **first loader**, which take their accounts packed and allocate through a system call; and the limit on **how much account data a transaction may load**, which senders now set to the byte.
- **The footer** ([`lib/Solana/Alpenglow.lean`](lib/Solana/Alpenglow.lean)). Mainnet runs Alpenglow: validators do not vote with transactions any more. They sign votes with BLS keys, and each block's footer carries the aggregates: a certificate that the previous block is final, and one of who voted on the slot eight back. A certificate names its signers by a bitmap over the validators in order of stake. Applying them rewrites some 650 vote accounts in every block: the slot each last voted on, its root, its timestamp, and its credits, which now count lamports of reward, half to the voter and half to the leader. The footer also sets the clock, to the second in the sysvar and to the nanosecond in an account of its own.
- **After the footer**: the blockhash joins the recent blockhashes; half of the signature fees are burned and the rest, with the priority fees, goes to whoever collects for the leader; the slot is marked in the slot history; what was sent to the incinerator is destroyed.
- **The hash**: the lattice hash moves by exactly what changed (every changed account taken out as it was, put in as it is), and is hashed with the rest.

The state is the snapshot's store, never written; accounts that blocks change are held in memory as they now are, and written to a log of the same kind as the store's when enough are held, each once however often it changed.

How it was found, since a hash that does not match says nothing about why: a public RPC gives, for each transaction of a block, its status, fee, compute units and the balance of every account afterwards. The replay prints the same (`--lines`), and the first disagreement names the transaction. That took the first block from 9 of its first 11 transactions to 333 of 333; then the leader's fee reward matched the RPC's to the lamport; and then, with the footer applied, the hash. The same loop found everything after it, one block at a time. Two findings were not in any transaction. Programs hand the pairing check points whose top bits are set; the library Agave reads them with treats those bits as flags and ignores one of them, so this must too. And once, every transaction of a block agreed and its hash did not: that block's leader collects its fees in its own vote account, which the footer had just rewritten, and the fee deposit was putting the old version back.

**What is checked beyond the hash.** A footer's certificate that a block is final is verified: the validators its bitmap names must hold enough of the stake, and the aggregate must be their BLS signature of the vote ([below](#certificates)). The certificate of who voted eight slots back is not verified separately (the block that carries it is itself made final by a later certificate), and a transaction's blockhash is checked for being recent but not for having been used before: neither changes the hash of a valid block.

## Execute the chain

Six hundred blocks are two minutes. The chain makes 400,000 a day, and somewhere in them is every instruction of every program anyone still uses. `replay --live` does not stop at a count:

```console
$ ./build/leansol replay --state state --blocks spool --live
state        slot 474737382, bank hash C93nGyi4o4x5PELvCsSGcdEoWjNe3CEG6j3B7m4whowH
slot 474737568: 186 blocks executed, every bank hash matching · 86 ms a block · 50097 slots behind
...
slot 474767941: 23213 blocks executed, every bank hash matching · 107 ms a block · 64655 slots behind
epoch 1099: 1347124 stake accounts, 655 validators admitted; 16,261,043,772,215 lamports of commission and 45,480,186,111,817 of stake rewards, the latter to 1068508 accounts over 522 blocks; the epoch's budget is 61,809,996,919,773
slot 474768099: 109 blocks executed, every bank hash matching · 125 ms a block · 65397 slots behind
```

- **Which block is next.** Blocks are files in a directory: a node run with `--spool` saves every block it verifies there, and the executor fetches the ones that are missing itself, from validators, with a few dozen processes (each block verified as `leansol block` verifies one). A block is executed as soon as it is there and the block it is built on has been: a validator votes for a block only after executing it, before anyone knows whether it will be final.
- **Ahead of finality.** What the bank carries from block to block is one value, a `Chain` (slot, bank hash, lattice hash, recent blockhashes, supply, the programs loaded, the epochs' stakes, ...), and executing a block makes a new one from its parent's and changes nothing else. A block's changed accounts are held apart, a layer over the accounts of the last final block, so a chain costs what its own blocks changed and executing on one copies nothing large: the 600 blocks above take 0.5% more instructions than when a block was executed in place. The executor keeps the last final chain and a tree of those not yet final, forks included. Once a later block's footer carries a certificate, [checked](#certificates), that a block is final which leads back to one of them, parent by parent and id by id, that block's layer joins the final accounts and every chain not built on it is dropped; a dropped chain leaves nothing on disk, since only final ones are ever saved. On mainnet a footer usually proves the block before it final, so a block is executed about a slot before it is known to be; where footers prove nothing for a while, several blocks run ahead on each other's chains.
- **Keeping the state.** Changes stay in memory; every few minutes the changed accounts of final blocks are appended to a log and a small file beside it records the slot, the bank hash, the lattice hash, the supply and where the log ends. That file is the state: a later run opens the log up to that point and goes on from there, and a process killed at any moment loses only what it had not saved. Executed blocks are deleted once the state past them is saved.
- **Stopping.** A block whose bank hash is not the one its footer states (a leader's mistake, or worse) is not built on, and the executor goes on. If the chain then makes that block final, it is this client that is wrong, and it stops: the state on disk is the last one saved, the blocks since are still there, and `--resume --lines` replays them from that state with a line per transaction, to be compared with a public RPC's record of the block. Everything below was found that way.
- **Telling the vote service.** With `--votes PORT`, a UDP datagram goes to 127.0.0.1:PORT for each block executed (`1`, slot, id, parent slot, parent id, whether its bank hash is its footer's), each block made final (`2`, slot, id) and each epoch whose validators are known (`3`, epoch, once `STATE/replay/signers-EPOCH.bin` lists them in the order certificates count them: vote account, identity, BLS key, stake), the last kind again every ten seconds.

- **On several cores** ([`client/Parallel.lean`](client/Parallel.lean)). Most of a block's time goes into running its programs. With `--workers N` the executor forks N processes at its start, before it holds the state, and works out for each block which transaction must wait for which: one that uses an account an earlier one writes, or writes one an earlier one reads (programs called and lookup tables count as read; what the runtime makes read-only does not count as written). A transaction goes to a free worker as soon as all it waits for are kept, with its accounts as they then are; the worker runs it and sends back what it changed, which is kept as it comes. Transactions that share no account give the same accounts in any order, and the counters and the lattice hash are sums, so the bank hash is the one one-after-another gives. A worker registers programs as the executor does: a program's code goes to it once for each version (and a first-loader program once at all), and when a transaction kept changes a program, every worker forgets every program. Over 1,700 frozen mainnet blocks with 8 workers every bank hash matched; past the first few hundred blocks, while the workers translate what they run, a block took 122 ms against about 180 one after another (×1.45). What is left of a block's time is mostly the executor's own: reading and sending the accounts, keeping the changes, and the lattice hash.

**What mainnet used that 600 blocks had not.** Run from a snapshot, it stopped a dozen times in its first 47,000 blocks, each time at something real (and once before that, at the fourth block: the snapshot lists its recent blockhashes in no order): a transaction closing a program names the program's code account itself; the **Ristretto** forms of the curve system calls (RFC 9496, in [`lib/Crypto/Ed25519.lean`](lib/Crypto/Ed25519.lean)); the **vote program**, which validators still use to withdraw from their vote accounts, to change their commission and to say who collects it; the limit of 64 instructions a transaction, nested calls included; the system program's newest instruction, for creating an account that already holds lamports, and the loader's oldest way of making a program larger; a transfer of zero lamports from an account the system program does not own, which programs use to have balances they changed written back; a program wrongly taken for closed, which only a process that had run for an hour could show; the system call that tells a program how much stake is active, used by one transaction in thousands of blocks; addition in the second group of the alt_bn128 curve, least significant byte first, for a zero-knowledge program; the rule that an account changes owner only when its data is all zeros; a withdrawal that closed a vote account still laid out the way accounts were before Alpenglow, untouched for months; the first confidential token transfers, which brought a whole native program with them ([the ZK ElGamal proof program](#the-programs-every-chain-starts-with)); a program that read past the end of an account's data, which [is an error now](#where-a-programs-memory-ends); and a program calling one the transaction had not listed among its accounts, which validators refuse. Between the eighth stop and the ninth lay 23,700 blocks; before the last five, 120,000, 33,000, 1,400, 27,000 and 54,000. Later, a program that decompresses and pairs points of BLS12-381 brought the system calls of SIMD-0388 ([`lib/Solana/BlsCalls.lean`](lib/Solana/BlsCalls.lean), on the curve already here for certificates): points of both groups validated, decompressed, added, subtracted, multiplied and paired, in either byte order, read and refused exactly as blst does. [`tests/blscalls.lean`](tests/blscalls.lean) runs the cases of the crate Agave uses, and some two hundred more; the crate, outside the repository, prints the same report.

**The turn of an epoch.** Every 432,000 slots, a day, the chain settles an epoch in the first block of the next ([`lib/Solana/Epoch.lean`](lib/Solana/Epoch.lean), [`tests/epoch.lean`](tests/epoch.lean)), and all of it goes into that block's hash:

- every delegated stake account (1,347,124 of them) is read; stake that was warming up or cooling down moves on by the share the cluster's history allows, in integers;
- the validators with a BLS key, stake, and lamports enough are admitted to the epoch after (655), and each pays 0.8 SOL for it, which is burned;
- each stake account is owed its share of what its validator earned in credits, less the validator's commission, which is paid at once; the rest (to 1,068,508 accounts) is paid over the next 522 blocks, 2,048 accounts a block, in an order set by a keyed hash (SipHash-1-3) of each address;
- the new epoch's budget is the inflation rate times the supply times the epoch's length in years, **in double-precision floating point**, power function included. The compiler has no floating point, so [`lib/Double.lean`](lib/Double.lean) is IEEE 754 in integers: add, subtract, multiply, divide, and a power computed to 190 bits and rounded once. It agrees with the processor on thousands of random cases ([`tests/double.lean`](tests/double.lean)) and gives mainnet's budget for epoch 1099 to the lamport. The supply has to be exact for that, so every lamport burned or created is counted from the snapshot on.

The first block of epoch 1099 matched the first time it ran; so did each of the 522 blocks that paid the rewards. Reading the stake accounts takes about 20 seconds, once a day.

### Certificates

Under Alpenglow a block is final when validators holding four fifths of the stake have voted for it, or three fifths have and three fifths have voted that its slot is final. They sign with BLS keys, whose signatures add: a certificate is one signature (96 bytes) and a bitmap of who signed, and checking it is two pairings whoever signed. Until this was written the executor took a leader's word that such a certificate existed. Now it checks ([`lib/Crypto/Bls12381.lean`](lib/Crypto/Bls12381.lean), [`tests/bls.lean`](tests/bls.lean)):

- **The curve**, in 600 lines. Numbers modulo a 381-bit prime are six 64-bit words in Montgomery form. One kind of point serves the curve and its twist (a point of the plain curve is a point over pairs of numbers whose second halves are zero), and the twelve-fold field is polynomials in `w` over pairs, `w⁶ = 1 + u`. The final power uses `3(p⁴ − p² + 1)/r = (x − 1)²(x + p)(x² + p² − 1) + 3`, five powers by the curve's parameter instead of one of 1,270 bits.
- **A message's point** (RFC 9380). A vote is hashed with SHA-256 to two pairs of numbers, each mapped to a point of another curve and carried over by a map of degree three, whose published coefficients, 381 bits each, all turn out to be small fractions (304/9, −8/3, …), so no table is needed.
- **Whose keys.** The validators of the slot's epoch in order of stake, as the bitmap counts them. Their keys are added once; a certificate's key is that sum less the few who did not sign.
- **Which block.** The certificate names a block by its id: the root of a Merkle tree over the roots of the block's sets of shreds and of what it is built on. The executor computes the id of every block it holds, and follows a certificate back only through blocks whose ids fit.

A check takes about 19 ms. The report of [`tests/bls.lean`](tests/bls.lean) (points, hashes, signatures alone and added up, the thresholds) is reproduced line for line by blstrs, the library the validators use (`make oracle`); the 600 blocks of the test set carry 599 real certificates, all of which hold, and with one bit of one bitmap flipped the replay stops at that block.

**Features from the chain.** New rules ship switched off and are switched on for everyone in the first block of an epoch, once their feature account exists. [`lib/Solana/Features.lean`](lib/Solana/Features.lean) lists the 35 features Agave 4.4.1 knows that mainnet has not switched on (the other 255 are on, and their rules are simply this client's). The executor reads from their accounts which are on, and the first block of an epoch turns on any that are waiting exactly as Agave does: it writes the account, then changes rent (four of them), inflation (two) or creates the zk token program (one). Three system calls, how deep programs may call one another and the zk token program follow the set. One listed rule is not written yet (block revenue sharing): if the chain turns it on, the executor names it and stops, rather than go on to a bank hash that differs. The rules for inflation agree bit for bit with Agave's formula; [`tests/features.lean`](tests/features.lean) covers the rest.

**What is still missing.** The log of changes grows (8.5 GB over the first 170,000 slots); `leansol replay --compact`, run with the executor stopped, keeps only the latest record of each account.

### Leading

When the schedule names a validator to lead a window of four slots, it makes their blocks. With `--identity FILE` the executor does, as Agave does: once the vote service finds the window ready to be built on (its parent certified, every slot between certified skipped; `STATE/replay/ready.bin`), it builds the window's first block on that parent, if it has executed it, sending it as it is made: the header at once, then the transactions in batches as they are chosen and executed, taking more as they come, until 56 ms before the slot's 200 ms are up; then the footer with the bank hash it arrived at, and the tick that ends the slot. Then the next slot's, each on the one before. Its blocks are saved, executed and voted on here like any other. No slot is ever led twice, which would be two blocks for one slot: the last slot led is on disk (`STATE/replay/led.bin`, fsynced) before its first shred goes.

- **Transactions in** ([`client/TpuTile.lean`](client/TpuTile.lean), [`lib/Net/Quic.lean`](lib/Net/Quic.lean)): with `--tpu-port`, the node names the port in gossip (contact-info sockets 7 and 8, where mainnet's RPC nodes then list it as `tpuQuic`) and takes transactions there as Agave's server does: QUIC with the protocol `solana-tpu`, a certificate from the sender, one transaction on each stream the sender opens, 128 streams at a time and more granted as they end, a stream longer than 4,096 bytes or empty closing the connection. A transaction that is new and valid on its own goes to the executor (`--transactions`) in a ring the two processes share through a file in memory (`Ipc.Ring.openFile`), which holds 8,192 of them; the loopback would not do, since the kernel keeps about 150 datagrams for a socket unless its limits are raised. Agave's own QUIC client (its quinn and TLS crates, outside this repository) sent 300 transactions to it on 300 streams in 96 ms, and all came through.
- **What may go in** ([`lib/Solana/Leader.lean`](lib/Solana/Leader.lean)): one transaction that breaks a rule makes every validator reject the whole block, so a leader checks what replay trusts. On its own: its size, an encoding exactly as it would be written back, the counts of signatures, keys, instructions and their accounts, every signature. Against the chain, executed in turn by the same code that replays blocks (`step`, choosing): a recent blockhash or a durable nonce, not processed already on this fork (a status cache of the last 151 blocks, kept for every block executed), a fee it can pay; and the block's limits, 50 million units, 20 million on any account written, 50 MB of accounts created, each transaction admitted on its estimated cost and counted at its actual one. Which go first is the leader's choice, and it is Agave's: the most fee kept for the block they take (`Leader.priority`: the priority fee and half the fee per signature, per unit of estimated cost), those that come during the slot ranked among themselves.
- **Sent as it is made** (`Stream`, in [`client/RunReplay.lean`](client/RunReplay.lean)): the block is executed once, as it is made. Each transaction chosen joins an entry (64 at most); a batch of entries goes out, cut into shreds and sent down the turbine tree, as soon as it holds two sets' worth or when no more transactions are waiting; at most every 10 ms the transactions that have come are taken. Its blockhash is that of the last entry sent, and its time is when it ends, within what validators allow.
- **Rewards in its footer** ([`lib/Solana/VoteService.lean`](lib/Solana/VoteService.lean), `Pool.rewards`): the leader of a slot names, in its footer, who voted eight slots before, and is credited half of what they earn. The vote service keeps the votes it hears for that long past the root, as Agave does. As a window begins, the executor tells it so, and it writes the window's reward certificates: who voted to skip the slot, and who voted for the block most of the stake voted for, each one bitmap and one aggregate signature, and each only if the signature holds. The executor reads them as each block's footer is made, at the end of its slot, and checks them again against the slot's validators before they go in. The reward certificates of real mainnet footers, made by Agave leaders, hold under the same check.

- **The block** ([`lib/Solana/Block.lean`](lib/Solana/Block.lean)): a header naming the parent and its id, the entry batches chained from the parent's blockhash, a footer with the bank hash, the time and the certificates, and the tick that ends the slot. [`tests/produce.lean`](tests/produce.lean) reads a mainnet block's pieces back and makes the block again under a key of its own: every data shred comes out the leader's byte for byte past the signature, so each of its Merkle roots verifies against the real leader's signature, and the block id is the same. Over 87 recent blocks all 77 from Agave leaders came out the same.
- **The shreds** ([`lib/Solana/Shred.lean`](lib/Solana/Shred.lean), `Shred.make`): full sets of 32 data shreds while more than a set's worth is left, then one padded with empty shreds; 32 coding shreds each by Reed-Solomon; one Merkle tree over the 64, its root signed; each set chained to the one before; the slot's last set re-signed, with room for each relaying node's signature.
- **Where they go** ([`lib/Solana/Turbine.lean`](lib/Solana/Turbine.lean)): each shred to the root of its tree, drawn by stake from the epoch's nodes with ChaCha8 seeded by the shred, and to the leader four slots on. [`tests/turbine.lean`](tests/turbine.lean) checks the draw against Agave's own test vectors and against mainnet: this node held no stake in epoch 1100, so every shred it was sent came from one of the 200 nodes the root sends to, and every one of 400 relayed shreds was signed by a node our tree puts there.

With `--shadow N` the executor makes, for every Nth window, the block it would make as that window's leader, executes and checks it, and says so, without sending it:

```console
slot 475632540: as its leader this node would make block 8xao1i4fFN8SNtMSK5MWDWLNJgdZRaC17YixfDK9aCX9 on slot 475632539: 0 of 0 transactions, 192 shreds, bank hash Fvp2oJPLyZUCAcb6Gjb1Xa6wetgj3gMQyyvY1xN6E7sY, valid, in 7 ms; its first shred to HEL1USMZKAL2odpNBj2oCjffnFGaYwmbGmyewGv1e2TU at 64.130.38.6:8002
```

Without `--live`, `--shadow N` makes every Nth block of a stretch of mainnet again from its own transactions, offered with the previous block's again, as this node would lead the slot, and then executes the block it made as a validator would. With `--transactions FILE`, half of each block's transactions come through the ring while the block is being made.

```console
slot 475808956: led again from its 1108 transactions and the previous block's, most fee first: 1108 of its own went in, 0 of the others, in 4032 shreds; executed as made, the bank hash it states; the block is valid
```

Over 400 blocks, every third made again: all 134 came out valid, each executed as made gave the bank hash its footer states, none took a transaction already processed, and 89,507 of their 89,537 own transactions went in. The other 30 were refused because fee order ran them before what they depend on, for instance before the transaction that creates their fee payer. With half arriving during the block, all that came before its time was up went in.

**What is still missing.** The status cache starts with the executor, so a block takes transactions only once 151 blocks have been executed. Footers carry no certificate that a block is final (which earns nothing), and a reward certificate is left out whole if one vote among its signatures is false, since votes are checked as a sum. A window is not given up when a later one becomes ready. The public node has not yet been in a leader schedule. While at the tip it also made its blocks in shadow, every fifth window, to keep the path tested.

## Speak to validators

Validators send each other their votes as QUIC datagrams, inside connections opened by a TLS 1.3 handshake in which each side shows a certificate around its identity key and signs the handshake with it. Nothing else is accepted on that port, so a node that is to vote needs both protocols, and this one writes them itself, in 1,100 lines:

| | |
|---|---|
| [`lib/Crypto/Hkdf.lean`](lib/Crypto/Hkdf.lean), [`Aes.lean`](lib/Crypto/Aes.lean), [`X25519.lean`](lib/Crypto/X25519.lean) | keys out of secrets (HMAC, HKDF), AES-128 with GCM, and the key agreement, on the field Ed25519 already had |
| [`lib/Net/Tls.lean`](lib/Net/Tls.lean) | the handshake, both sides: one cipher suite, one group, one kind of signature, which is what validators use with each other |
| [`lib/Net/Quic.lean`](lib/Net/Quic.lean) | packets and their protection at three levels, acknowledgements, the handshake's bytes in order, datagrams; no streams. A connection is a value: a datagram goes in, the connection and the datagrams to send come out |

```console
$ ./build/leansol quic 208.115.249.134:8003
to 208.115.249.134:8003 as 8zvjcYnANdc9vndpypYSGPk8EsGEb9jUY3Tajazfa1kX, speaking solana-tpu
  0 ms: keys agreed
  0 ms: the handshake is complete; the other side is 3EiyHzKas9r2yuos1fpELNgWoGKwbGv7ezUEg4mgpT6T
  27 ms: and it has confirmed it
  closed
```

That is a mainnet validator, at the port where it takes transactions (which anyone may connect to), and the identity it proved is the one the cluster knows it by. The same handshake completes with Agave, Jito and the clients built on them, and with Firedancer, which first asks a client to begin again with a token, to see that it is where it says it is.

Where a validator takes votes is in its gossip record, and the node now keeps it (`"votes"` in `/nodes.json`: 2,400 nodes name one). There the handshake completes just the same, with the other protocol name, and then the validator closes the connection with its own code for the reason:

```console
$ ./build/leansol quic 94.31.53.9:8011 alpenglow-v1
to 94.31.53.9:8011 as CPCEQYLRTvpFbHyPp3e9nymVrP74TGEUZmAgF9YiomzV, speaking alpenglow-v1
  100 ms: the handshake is complete; the other side is BuH1zaHCo3Qvn4PyPJzGTtYmeomxehNDh66wfkiZc499
  244 ms: and it has confirmed it
  closed by the other side, code 3 (application): NOT_ADMITTED
```

Votes are exchanged among the validators admitted to the epoch and nobody else. Admission is a matter of a vote account, a BLS key and stake; the key is derived from the node's identity key by a fixed recipe ([`Alpenglow.blsSecret`](lib/Solana/Alpenglow.lean)), and the validators' own BLS library derives the same key and the same proof of holding it ([`tests/bls.lean`](tests/bls.lean)).

[`tests/quic.lean`](tests/quic.lean) checks the ciphers on published values (the RFCs' and NIST's) and then has two ends of a connection talk in memory: the handshake, datagrams both ways, a packet repeated or changed (dropped), a server that speaks another protocol (refused, and told so), and lost datagrams sent again.

The accepting side (`leansol quic --listen PORT`) has been run against the library validators use, set up the way they set it up (quinn and rustls with Agave's TLS helpers, in a program kept outside this repository): each end proved its identity to the other, datagrams of 6 to 1,000 bytes went both ways, each side renewed its keys and the other followed, the connection stayed up through its keep-alives, and it closed with the validators' own code for a normal close.

**What is said over it.** A vote is a BLS signature of a few bytes: the kind of vote, the slot, the block's id where one is meant, the cluster's shred version. Six kinds: that a block is its slot's, that a slot is final, that it is to be skipped, weaker second votes for a block or for skipping, and one for the chain's first block under these rules. Enough votes of a kind make a certificate: the signatures added up, with a bitmap of who signed by rank in the epoch's stake order, two ranks to the bit or, where a certificate may mix a vote with its weaker second, five ranks to the byte in threes. [`lib/Solana/Votes.lean`](lib/Solana/Votes.lean) is those twelve messages in 130 lines: their bytes, casting a vote, and checking a vote or a certificate against the epoch's validators. [`tests/votes.lean`](tests/votes.lean) prints votes and certificates for seven validators; Agave's own crates, in the same program outside the repository, print the same bytes and the same verdicts.

**When to vote.** [`lib/Solana/Voter.lean`](lib/Solana/Voter.lean) is the rules as a value that takes events and says what to do: a block that was executed and found valid, a certificate that was checked, or the time goes in; votes to send, a new root, or a block to fetch come out. Slots come in windows of four. The first block of a window is voted for only if its slot and parent are *ready* as a pair (the parent certified, every slot between certified skipped); a later block only if it is built on the slot before and this validator voted for that very parent; a slot not voted in by its deadline is skipped along with the rest of its window; a slot is voted final only on a certificate for the very block voted for, and never after a skip there. The second votes help the chain past a leader that showed different blocks to different validators: once this validator has voted in a slot, a block with two fifths of the stake (or one fifth, and three fifths for it or to skip) gets a notarize-fallback, and a slot whose block it voted for gets a skip-fallback when two fifths voted to skip or for other blocks; either rules out the final vote there. When nothing has been final for ten seconds, the deadlines grow by a twentieth a window and the votes and certificates since the last final slot are sent again, 20 a second. The votes of the slots since the root are a record of 41 bytes a slot (and a line for each fallback), to be on disk before a vote leaves; put back after a restart, nothing recorded is voted otherwise, and no vote is sent in a slot from before the record. Every vote then passes a guard ([`lib/Solana/VoteGuard.lean`](lib/Solana/VoteGuard.lean)) before it is signed: it is refused if it contradicts one cast before in its slot by the table validators ban each other by, whatever the rules decided. [`tests/voter.lean`](tests/voter.lean) walks it through small histories: a window that goes well, late slots, a leader's two versions of a block, certificates in either order, restarts with the record, with a stale one, and with none.

**Voting.** `leansol vote` joins the rules to the network ([`client/RunVote.lean`](client/RunVote.lean); what it decides, apart from sockets and files, is in [`lib/Solana/VoteService.lean`](lib/Solana/VoteService.lean)). The executor reports to it, in datagrams to 127.0.0.1, each block it has executed and whether it is valid, each block it has proven final, and each epoch's validators once it has written them down. It exchanges votes with the validators of the root's epoch (and of the next in its last 30,000 slots, of the one before in its first 8): to each, at the vote address gossip gives, one connection that only sends, kept alive every 2 seconds and opened again within a second whenever it closes; from each, connections to its own vote port, where a vote counts as the validator's whose identity the handshake proved, and anyone else is turned away with NOT_ADMITTED. Each vote goes into the record, and the disk is made to hold it (fsync), before it is signed; then it goes to every peer once, and so does each certificate the first time it is seen, at most 50 a second, which is what validators take from each other without dropping any. Votes that arrive are counted, once per validator and never against what it voted before in the slot; when three fifths of the stake agree, their signatures added up are a certificate, which is checked like any other before it is used. The node tells gossip where it takes votes with `--vote-port`.

```console
$ ./build/leansol vote --shadow --identity identity.key --vote-account Ht7wK9baFqZe1SPAkQZWbBzrJWuwQvMWjjSozko1Z48t --state state
from the final block AJzC6BxU of slot 475212891
655 validators to exchange votes with, 654 with a known vote address; this one would send to them (shadow)
slot 475212896: would vote for QMYsWpCk, final · certificates: proven final by the executor · the network: QMYsWpCk final, as voted · root
slot 475212897: would vote for BKVi6dtG, final · certificates: proven final by the executor · the network: BKVi6dtG final, as voted · root
```

`--shadow` does everything but send. Fed 1,700 of mainnet's blocks at the chain's pace, with a restart halfway that kept the record, it would have voted for 1,677 blocks and every one of them is the block of its slot that became final; it would have voted final 1,636 times, each beside a vote for that very block and a certificate that it was notarized; never for a block and to skip in one slot; and after the restart nothing recorded was voted otherwise. Against a validator built from Agave's own crates (quinn, rustls, its message and certificate crates, outside this repository) its votes decode and their signatures hold under the BLS key Agave derives from the identity, the certificates it makes of that validator's votes and its own hold under Agave's verifier, the certificates it receives are used and sent back, a false one is not, both connections outlive 7 idle seconds, a stranger is closed with NOT_ADMITTED, and a datagram on the connection it opened closes that one with FLOODING and brings a new one a second later. Three mainnet validators, dialled for 3 seconds as if this node were admitted, completed each handshake and closed it with NOT_ADMITTED, as they must until it has stake. [`tests/voteservice.lean`](tests/voteservice.lean) shows the choices: whom it speaks to as epochs turn, the budget, whose votes count, the certificates it makes and passes on, the record across a restart.

### What is proven about it

The decisions the vote service makes are proven in [`proofs/`](proofs/), about the very functions it runs, and checked by Lean's kernel on every `lake build` (no `sorry`; `#print axioms` lists only Lean's three standard ones):

| | theorem | says |
|---|---|---|
| safety | [`VoteGuard.safe`](proofs/Proofs/VoteGuard.lean) | from a record with no contradiction, whatever votes are put to the guard and however the root moves, no two of all the votes ever cast contradict each other (a block and a skip, two blocks, final and a skip or a fallback, a block and its own fallback). Each vote passes the guard before it is written down, and one that would contradict stops the service, so the record never holds a contradiction; after a restart the guard holds the record from its root, and refuses what is before it |
| | `VoteGuard.restart_safe`, `restart_refuses` | after a restart the guard is the record on disk (`Guard.ofRecord`), whatever it holds and whatever block the executor first reports final: a vote contradicting any vote of the record is refused, and no vote let through since contradicts one of the record or another |
| | `VoteGuard.fallback_limit`, `complete` | a fallback is cast only while fewer than three for other blocks of its slot are on record, and the record holds every vote of the slots from the root on: no validator sees a fourth |
| liveness | [`Voter.parentReady_arms`](proofs/Proofs/Voter.lean) | when a window becomes ready to be built on, every slot of it gets a deadline (unless the window's deadlines run already): `i + 1` slot times after, plus a wait of at most an hour |
| | `Voter.tick_live` | when the time passes a deadline, the slot is voted in, a block or a skip, unless the root has passed it |
| | `Voter.skipWindow_live`, `skip_keeps` | a deadline skips every slot of the window not voted in; a vote noted is never taken back |
| | `Voter.keeps_run` | no event the rules are given (a block, a certificate, the stake that voted in a slot, a stall, the time) moves the root back, takes a deadline away but by firing it, or takes back a vote, unless the root passes its slot |
| | `Voter.voted_by_deadline`, `deadline_met` | end to end: once a window is ready, whatever events follow, by now + at most an hour + one slot time its slot is voted in, unless the root has passed it |
| DoS | [`VoteService.rate_limit`](proofs/Proofs/VoteService.lean) | however datagrams come on a connection, at most `rate × seconds` of them are read (50 a second; a connection starts with none to spend, a validator may hold two, and new connections are begun at 200 a second at most, all peers together) |
| | `VoteService.outbox_bounded` | at most 250 messages wait to go out |
| | `VoteService.rankFor_window` | a vote counts only from a validator of its slot's epoch, never this one's own, for a slot from 8 before the root to 40 past the highest ready one: only staked validators' votes for slots near the chain's are kept |

**Checked against Agave.** A differential harness plays random scenarios (blocks built on blocks held, certificates of every kind, the stake that voted in a slot, the time passing) through Agave's own event handler and through `Voter`, and compares the votes cast after every event. On Agave's side the events come from Agave's own parent-ready tracker and stake counters, its timers on a virtual clock (the crate is `agave-votor` 4.3.2, whose rules are those of 4.4.1, line for line); on this side `Voter` works them out itself. Over 33,000 scenarios of 100 events, each fully determined by its seed, the two cast the same votes after every event (scenarios in which a slot is both final and skipped are left out: under Alpenglow's assumptions no chain can show both, and there this client lets the parent it adopts for a final block's window count for the slots a skip passes over, where Agave does not). It runs again, on fresh seeds, after every push. The harness is Rust, so it is kept outside this repository; it found five places where this client differed, all fixed: the root's block counts as certified for a fallback vote; the root moves only on a block or a finality, not on a deadline; a block final at once is final before its certificate counts for what may be built on, and the root moves before the rest of its window is armed; a waiting fallback is dropped once a later slot is final; certificates at the root are passed over.

What is not proven:

- **The compiler.** The theorems are about the source as the official Lean toolchain reads it; the binary is made by `leanc`, whose agreement with Lean is tested (above), not proven.
- **From a vote decided to a vote sent.** `tick_live` says the slot is voted in in the validator's state. The vote still may not leave: in a slot before the record after a restart, outside the epoch's validators, or when 250 messages wait already. That a window becomes ready at all is up to the network.
- **Beneath.** The sockets, QUIC, TLS and BLS are tested against the validators' own libraries, not proven; every datagram is decrypted before any budget is spent on it. The record's bytes on disk are tested to read back as written across restarts.
- **Memory per slot.** Within a slot each staked validator may vote for a block of its choosing, so what is kept of a slot grows with the square of the number of validators (some hundreds of KB on mainnet), bounded, but not by a theorem. A vote with a false signature spoils the certificate its kind would make here (others' certificates are still used), since votes are checked in sums.
- **The chain.** Liveness here is this validator's: that it votes in every slot by its deadline. That the chain then finalizes is Alpenglow's theorem, under its assumptions about stake and the network, and not proven here.

## Run on-chain programs

Solana programs are sBPF bytecode (versions 0 to 3). `leansol run` loads one and executes it in a virtual machine written in Lean: the loader, the interpreter, a translator to machine code for programs that run often, the memory map, the system calls, the compute-unit meter, and the runtime's rules for accounts and for programs calling other programs.

The programs it is tested on are themselves written in Lean. toly's [lean-svm](https://github.com/aeyakovenko/lean-svm) compiles Lean 4 to sBPF; seven of its example programs are checked in under [`tests/programs/`](tests/programs/), unmodified:

```console
$ ./build/leansol run tests/programs/counter.so --data 01 \
      --account counter:program:1000000:e703000000000000:w
program   tests/programs/counter.so · 1,256 bytes · 115 instructions
result    success
units     50 of 200,000
account   counter      lamports      1,000,000   data e803000000000000   (changed)
```

That is a counter account holding 999 (`e703…` little-endian) being incremented to 1,000 by a program written in Lean, compiled by lean-svm, and executed by a machine written in Lean, compiled by `leanc`. An account is `KEY:OWNER:LAMPORTS:DATAHEX[:FLAGS]`; addresses can be Base58, `program`, `system`, or any word, which becomes a stand-in address.

```console
$ ./build/leansol run tests/programs/vault.so --data e067350000000000 \
      --account authority:system:0::s \
      --account vault:program:10000000:8f76fd501bb68ef71f4e276bc28f29bce1003b0c2c9d9478de81b5bfc0cde1e9:w \
      --account dest:system:2000000::w
result    success
units     195 of 200,000
log       lean-svm: vault transfer ok
account   vault        lamports      6,500,000   data 8f76fd50…   (changed)
account   dest         lamports      5,500,000   data (no data)   (changed)
```

**It meters exactly like the real thing.** lean-svm's own test runner executes these programs on Agave and reports their compute units. The virtual machine here must produce the same numbers on the same inputs, and does:

| program | what it exercises | compute units (Agave = this VM) |
|---|---|---|
| Noop | entry and exit | 2 |
| Counter | account checks, checked arithmetic | 45 / 50 / 52 (init / increment / add) |
| Vault | three accounts, lamport transfer, `sol_log_` | 195 |
| HashCheck | `sol_sha256`, the Clock sysvar, stack buffers | 413 |
| Amm | calls Token and Token-2022; signs for its vaults | 292 / 4,690 / 4,690 / 4,708 (init / add / swap / remove) |
| BondingCurve | mints and burns Token-2022 as the mint authority | 227 / 4,980 / 3,701 (init / buy / sell) |
| DutchAuction | Token-2022 NFT escrow, the Clock, SOL through the system program | 3,296 / 4,672 (create / buy) |

Getting there means matching the reference interpreter's quirks, such as 32-bit add, subtract and multiply sign-extending their results in sBPF v0 while the other 32-bit operations zero-extend. [`tests/sbpf.lean`](tests/sbpf.lean) also checks the failure paths: overflow, a missing signature, a foreign owner, an exhausted budget.

`make programs` rebuilds the seven programs from lean-svm at a pinned commit (it needs the official Lean toolchain) and compares them byte for byte with the checked-in files.

### Programs calling programs

Almost nothing useful on Solana is one program. Moving a token means calling the token program; paying someone means calling the system program. The virtual machine does this: **cross-program invocation**.

The last three rows of the table are programs written in Lean that move real tokens. The token programs they call are not stand-ins: [`tests/programs/`](tests/programs/) holds the SPL **Token-2022** program (1.4 MB of Rust-compiled bytecode) and **p-token**, the program that serves the classic Token address, exactly as [LiteSVM](https://github.com/LiteSVM/litesvm) ships them. They run unmodified, called from Lean:

```console
$ ./build/tests/cpi          # tests/cpi.lean, lean-svm's own AMM scenario
loaded: amm 1350 instructions, token 11805, token-2022 53702
pool authority found with bump 255: on curve false
user holds 2000000 A and 2000000 B
init pool: success, 292 units
add liquidity: success, 4690 units
  vaults hold 1000000 A and 1000000 B
swap: success, 4690 units
  vaults hold 1100000 A and 909339 B; user holds 1090661 B
remove liquidity: success, 4708 units
  vaults hold 550000 A and 454670 B
```

One swap involves three programs: the AMM checks the trade, calls Token to take the user's token A, then calls Token-2022 to pay token B out of the pool's vault. The compute units of all of them add up to the number Agave reports, 4,690.

What that takes:

- **A real loader.** Programs from the Rust toolchain are not position-independent the way lean-svm's are: the loader applies their relocations (`R_BPF_64_RELATIVE`, `R_BPF_64_64`, `R_BPF_64_32`) and resolves calls by symbol, as the validator does when a program is deployed.
- **The call itself** (`sol_invoke_signed_c`; the Rust convention is [below](#anchor-programs)). The caller's memory holds its own view of each account. Before the callee runs, the caller's changes are copied into the account store; after it returns, the callee's changes are written back into the caller's memory, including resized data.
- **Privileges.** A callee can be given only what the caller has: a signature the caller received, write access it received. Asking for more stops the transaction.
- **Program-derived addresses.** The pool's vaults are owned by an address made by hashing seeds with the AMM's own address, and chosen *not* to be a point on the Ed25519 curve, so no private key exists for it. Only the AMM can sign for it, by presenting the seeds. This is where the Ed25519 code written for gossip gets a second job: deciding whether 32 bytes are a curve point.
- **The account rules.** Only an account's owner may change its data or spend its lamports; read-only accounts stay unchanged; lamports are neither created nor destroyed. They are checked after every program returns and before every call. [`tests/sbpf.lean`](tests/sbpf.lean) includes three hand-assembled programs that break them, and must be stopped.
- **The system program**, built in rather than bytecode: transfer, create account, assign, allocate.
- **Agave's price list.** A call costs 946 units plus a unit per 250 bytes of instruction data and account data handed over; reading the Rent sysvar costs 124; deriving an address costs 1,500 per attempt. The totals only match if every one of these does.

From the command line, `--program ADDRESS=FILE` loads a program for the main one to call, and `--full` prints account data in full so one run can feed the next. [`examples/amm.sh`](examples/amm.sh) builds two tokens, a pool and a deposit that way, from nothing but `leansol run`:

```console
$ examples/amm.sh
$ leansol run amm.so --program Token=… --program Token-2022=… --data 01… (add 1,000,000 A + 1,000,000 B)
program   tests/programs/amm.so · 11,728 bytes · 1,350 instructions
result    success
units     4,690 of 200,000
log       Instruction: TransferChecked
account   pool         lamports     10,000,000   data 01ff06091e000000…   (changed)
account   vaultA       lamports     10,000,000   data 412d497fa453fec3…   (changed)
…
```

### Anchor programs

Most programs on Solana are written in Rust, usually with [Anchor](https://www.anchor-lang.com/), and they make their calls with a second calling convention, `sol_invoke_signed_rust`. It describes the same call with Rust's own data structures: account lists as vectors, and each account's balance and data behind an `Rc<RefCell<…>>`, so the virtual machine has to follow pointers through the caller's heap to find them, and write a changed length back into a slice header there. Both conventions are implemented.

[`tests/programs/anchor-vault`](tests/programs/anchor-vault/src/lib.rs) is a token vault written with Anchor, source included. Creating a vault is one instruction that runs five programs:

```
anchor-vault ──▶ system program            create the vault's state account, signed with derived seeds
     │
     └─────────▶ Associated Token Account  (a Rust program, unmodified)
                      ├──▶ Token           how big is a token account?   (answer comes back as return data)
                      ├──▶ system program  create it
                      ├──▶ Token           make its owner immutable
                      └──▶ Token           initialise it
```

**Checked against Agave itself, not against published numbers.** [`tests/oracle`](tests/oracle/src/main.rs) is a small Rust program that runs the same instructions on the same accounts through Agave's program runtime (via [LiteSVM](https://github.com/LiteSVM/litesvm)) and prints a report. [`tests/anchor.lean`](tests/anchor.lean) prints the same report from the Lean virtual machine. `make oracle` requires the two to be identical, byte for byte:

```console
$ make oracle
Agave's runtime and the Lean virtual machine agree on tests/anchor.lean
$ ./build/tests/anchor
owner EWFZJuFzfx1bdWH5wa67KL1joEvYhGF5m6cL9mjHp1V
vault 2j3hCg7jxGDmmQRdhbz3m7S5zjhxEisNfDGPPEHs7DsJ (bump 255)
vault tokens AFfWTiLfBi1r4d9euES5UFsxNdBcGhwA8XAXevcxNwMM
initialize: success, 26599 units
  log: Instruction: Initialize
  log: Create
  log: Initialize the associated token account
  vault: 81 bytes, 1454640 lamports, owned by the vault program: true
  vault tokens: 165 bytes, 2039280 lamports, owned by the token program: true
initialize again: custom error 0, 6130 units
  log: Instruction: Initialize
deposit 1500000: success, 7913 units
  log: Instruction: Deposit
  log: data: cjJHpFFzMIAZoSBDyJN7vrD5Jg1jgS2k8+t5CRyBVdoDZur02FwxZWDjFgAAAAAAYOMWAAAAAAA=
  vault holds 1500000, owner holds 3500000, recorded 1500000
withdraw 400000: success, 7959 units
…
withdraw 2000000: custom error 6001, 6841 units
  log: AnchorError thrown in src/lib.rs:50. Error Code: TooMuch. Error Number: 6001. Error Message: the vault does not hold that much.
…
withdraw by a stranger: custom error 2006, 6995 units
  log: AnchorError caused by account: vault. Error Code: ConstraintSeeds. Error Number: 2006. Error Message: A seeds constraint was violated.
```

That is every result, every compute-unit total (including on the failing paths), every log line, the Base64 event Anchor emits, both derived addresses and the rent paid for each new account. Agreement at that level is unforgiving. The first run was off by four units out of 26,599, and the cause was that Agave now describes rent as 6,960 lamports per byte with a threshold of 1.0 where older documentation says 3,480 with a threshold of 2.0: the same amount, but the token program takes a slightly different path to compute it.

### Whole transactions

An instruction is not what people send. They send a **transaction**: signatures, the accounts involved, and a list of instructions that take effect together or not at all, with a fee paid whether they do or not. [`lib/Solana/Transaction.lean`](lib/Solana/Transaction.lean) is the wire format (legacy and version 0, including accounts taken from address lookup tables): build, sign, serialize, parse, verify. [`lib/Solana/Bank.lean`](lib/Solana/Bank.lean) applies a transaction to a set of accounts the way the runtime does.

```console
$ examples/transaction.sh        # = leansol tx <Base64 transaction> --account <payer>:system:5000000000:
transaction  5SMtZuEK1Tmw7YLMBbPAxSRUPScz5UVDPCFmUZAah7d1xPKPdBrjqntqsv4PH8SwfwjQDL59afdNHa1yBCzsyqmD
             legacy · 1 signature · 4 accounts
fee payer    ECbPvoRPTunYYuu6iCP8gK4GzGX4nc5rPsUpAKoT6vV4
instruction  0: ComputeBudget111111111111111111111111111111 · 0 accounts · 9 bytes
instruction  1: 11111111111111111111111111111111 · 2 accounts · 12 bytes
result       success
fee          5,120 lamports
units        300 of 6,000
account      ECbPvoRPTunYYuu6iCP8gK4GzGX4nc5rPsUpAKoT6vV4  5,000,000,000 →  3,499,994,880 lamports   (changed)
account      FPP21sbqhr2LPjSnJkw5NBetPubeFG4PsQFBxHj8noTq              0 →  1,500,000,000 lamports   (created)
```

`leansol tx` takes a transaction as wallets and RPC nodes pass it around, the accounts it touches as they were before it (`--account`), and the programs it calls (`--program`). What happens, in order, each step with its own way of failing:

1. **Well formed, and signed.** Every signature is checked with the Ed25519 code that verifies gossip.
2. **The compute budget.** A transaction sets its own limits with instructions to the compute budget program: how many units, what price per unit, how much heap. Without them it gets 200,000 units per instruction, 3,000 for instructions of built-in programs, at most 1,400,000.
3. **The fee.** 5,000 lamports per signature, plus the price times the unit *limit* (not what is used), taken from the first signer before anything runs. Above: 5,000 + 20,000 micro-lamports × 6,000 units = 5,120.
4. **The instructions**, in order, each on the accounts as the previous one left them, all on one budget.
5. **Rent.** No account may end up holding less than its size requires, unless it holds nothing.
6. **All or nothing.** If any step from 4 on fails, every change is dropped except the fee. An account left with no lamports ceases to exist.

**The sysvars** are how programs learn about the chain around them, and all of them are here: Clock, Rent, EpochSchedule, EpochRewards, SlotHashes, SlotHistory, StakeHistory, RecentBlockhashes, Fees, LastRestartSlot, and Instructions, through which a program reads the transaction it is part of. Programs reach them three ways (a system call per sysvar, one generic system call by address, or as accounts), and all three are provided. A program can also ask what ran before it (`sol_get_processed_sibling_instruction`).

**The Ed25519 program** is the one built-in program that is not accounting: its instruction lists signatures for the runtime to check, so a program can require "a message signed by this key" and find the proof in the transaction's instructions rather than pay to verify it in bytecode. It costs a signature's fee and no compute units.

**Checked against Agave, again.** [`tests/transaction.lean`](tests/transaction.lean) builds twenty transactions, signs them with real keys, and applies them; [`tests/oracle`](tests/oracle/src/main.rs) builds the same twenty with Solana's SDK and applies them on Agave's runtime. `make oracle` requires the reports to be identical. They start with each transaction's signature, so the two sides also agree on every byte that was signed.

| transaction | result on both | fee | units |
|---|---|---|---|
| transfer with a priority fee | success | 5,750 | 450 |
| create an account, hand it to a program, call it three times (two signers) | success | 10,000 | 295 |
| three instructions, the last one overflows | `InstructionError(2, ArithmeticOverflow)`, earlier changes undone | 5,000 | 251 |
| leaves an account below the rent minimum | `InsufficientFundsForRent { account_index: 1 }` | 5,000 | 150 |
| a signature checked by the Ed25519 program, then read by a program | success | 10,000 | 6,410 |
| a signature that does not match | `InstructionError(0, Custom(2))` | 10,000 | 0 |
| the same budget instruction twice | `DuplicateInstruction(1)` | not charged | |
| a 64 KiB heap | success; the extra heap costs 8 units | 5,000 | 7,632 |
| a budget the program exceeds | `InstructionError(1, ProgramFailedToComplete)` | 5,000 | 2,000 |
| a budget too small for a transfer | `InstructionError(1, ComputationalBudgetExceeded)` | 5,000 | 200 |
| a payer with no account / too little | `AccountNotFound` / `InsufficientFundsForFee` | not charged | |
| a signature that was tampered with | `SignatureFailure` | not charged | |
| an account sends everything it has | success; the account no longer exists | 10,000 | 150 |

The sysvars are compared the only way that counts, by what a program sees. [`tests/programs/sysvar-probe`](tests/programs/sysvar-probe/src/lib.rs) is a small Rust program that asks for every sysvar in each of the three ways and logs the values, or a SHA-256 of the bytes for the big ones (SlotHistory is 131,097 bytes). Its logs are part of the report, so every byte of every sysvar is covered by the comparison.

[`tests/txformat.lean`](tests/txformat.lean) covers what the reference run does not: version 0 messages that take accounts from a lookup table, and a parser fed truncated, corrupted and random input.

### Every version of sBPF

Programs on mainnet are sBPF v0, and the instruction set has moved on since. The virtual machine runs all of it:

| version | what it changes |
|---|---|
| v0 | the original: fixed 4 KiB stack frames, system calls found by symbol when the program is loaded |
| v1 | functions move the stack pointer themselves |
| v2 | memory instructions re-encoded; explicit signed and unsigned division, remainder and high multiplication; 32-bit results zero-extended; no two-slot constant load |
| v3 | v0's instruction set again, plus 32-bit conditional jumps; system calls named by a hash in the instruction; a stricter file with nothing to relocate, constants at address 0 and code at 2³² |

[`tests/versions.lean`](tests/versions.lean) compiles one Rust program four ways and runs all four: 64-bit, 32-bit, signed, unsigned and 128-bit arithmetic on numbers taken from the instruction, so nothing is folded away by the compiler. The four must print the same results, each at its own cost:

```console
sBPF v0, arithmetic: success, fee 5000, 12784 units
sBPF v1, arithmetic: success, fee 5000, 12771 units
sBPF v2, arithmetic: success, fee 5000, 11597 units
sBPF v3, arithmetic: success, fee 5000, 13712 units
  log: u64: 2465395958572223728 18364703450382 713574 81621149086635842
  log: i64: 2465395958572223728 -81985283260 -637116 -364380129851053
  …
```

The Anchor vault is also compiled for v3 and put through its whole scenario, calling v0 token programs from v3 code. Both are compared with Agave 4.3, the first Agave to run v3: [`tests/oracle-next`](tests/oracle-next/Cargo.toml) is the reference runner built against it, from the same source as `tests/oracle`.

One thing worth knowing if you read older material: v3 changed while it was being specified. The sBPF crate inside Agave 3.1 describes a v3 that kept v2's arithmetic and put code at address 0; today's compilers and Agave 4 implement the one above. This follows what compilers emit.

### Programs as machine code

The interpreter spends about sixty machine instructions on each instruction of a program: fetch it, find out what it is, find its registers, do it, count it. [`lib/Solana/Jit.lean`](lib/Solana/Jit.lean) translates a program into x86-64 code that does the same thing directly. It is 750 lines of Lean, a tenth of them explanation: an encoder for the instruction forms it needs, and a translator of one run of instructions at a time.

```
r1 += 8                         add   rdi, 8
r2 = *(u64 *)(r10 - 16)         mov   rsi, [r14 - 16]
if r2 > r3 goto +5              cmp   rsi, rcx
                                ja    ...
```

- **Registers are registers.** sBPF's r0 to r9 live in ten machine registers, and an addition is an `add`.
- **The frame needs no check.** A program cannot write r10, its frame pointer, so a load or store at `r10 − 16` is known when the program is translated to lie inside the current frame, and is one `mov`. Every other access is checked against a table of the five regions of the address space: ten instructions.
- **Counting by the run.** Compute units are counted for a straight run of instructions at once, and a run the budget cannot finish is not started.
- **Memory zeroed only where it was written.** A program's stack and heap must start as zeros, 288 KB for every call. The memory is kept for the next call at the same depth, and only what the last run may have written is zeroed: the frames its calls reached, the highest place its other stores and its system calls wrote, and all of it after a call to another program. The translated code notes those stores itself; on mainnet blocks this saves 5% of the cycles.
- **The interpreter stays the definition.** The translated code does only what is ordinary: arithmetic, memory, jumps, calls and returns inside the program. For anything else (a system call, the end of the program, an address outside its memory, a division by zero, a budget about to run out, an instruction it does not know) it stops and names the instruction, and the interpreter carries that one out as it always has, errors and their wording included. Nothing has to be right twice.

**Translated as it runs.** A program is not translated in one go: it gets a stretch of addresses with a way in and an empty table, and each run of instructions (up to a jump, a call, a return, an instruction left to the interpreter, or a place another path jumps to) is translated the first time execution reaches it. Runs are chained: a jump to a run that exists goes there directly, and a jump to one that does not yet goes to a stub that waits; when that run is made, every jump waiting for it is patched to go straight there. Code that rarely runs (the ways out, the stubs) is kept apart from the runs, so that what runs often lies together. This is the design of toly's [lean-svm-jit](https://github.com/aeyakovenko/lean-svm-jit), ported into Lean here rather than linked, to keep the client free of dependencies. So a program runs as machine code from its first call, and code that never runs is never translated. On 400 mainnet blocks it takes 5% fewer cycles per block than translating whole programs did, and every bank hash matches.

**A bounded cache.** Translated code is kept within 256 MB by pick-two eviction (toly's suggestion; Agave's program cache does the same): while there is more, of two programs with code, picked at random, the one that has run less often gives its code back and is translated again if it runs again. It keeps its addresses, so every unfinished fork the executor holds can still use it.

Running bytes the program itself just wrote takes a door that Lean does not have. [`lib/Fast.lean`](lib/Fast.lean) has it as a few functions: `codeReserve` (addresses for machine code), `codeWrite` and `codeRead`, `codeDiscard` (give the memory back) and `run` (call it). `leanc` compiles them to a memory file mapped twice, once to be run and once to be written, so that no page is ever both writable and runnable and writing a run costs no system call, and to an indirect call. Under the official toolchain the door stays shut: `codeReserve` declines, and the interpreter runs everything.

That makes the test simple. [`tests/jit.lean`](tests/jit.lean) runs 1,500 random programs: arithmetic of every kind and width, loads and stores in the frame, the heap, the account, the program's own file and nowhere at all, jumps, calls into the middle of things, budgets that run out anywhere. Its expected output was written by the official toolchain, which is to say by the interpreter; `leanc`'s output comes from the machine code and must be the same file. (Its first run found a call that landed in the second half of a two-slot instruction.) The bytes the translator writes must be the same under both compilers too. And the 600 mainnet blocks reach the same bank hashes either way: `leansol replay --interpret` runs them with no translation, in 134 seconds instead of 73.

### Where a program's memory ends

A program sees each account's data followed by 10,240 bytes of room to grow into. Validators used to hand that room over as zeros. Since mainnet's epoch 1097 an account's data is mapped into the program's memory as it is: the room is not there until the program writes to it, an account the program may not change cannot be written at all (not even with what it already holds), and both are errors the moment they happen, costing the program everything it had left to spend. The machine keeps, for each account in the input, where its data starts, how much of it is there and whether it may be changed ([`Input`](lib/Solana/SbpfBase.lean)), and every access goes through that; the translated code is given one stretch of the input at a time and asks the interpreter for anything else, so the 600 blocks take 6% longer.

[`tests/memory.lean`](tests/memory.lean) runs a small program written for the purpose ([`memory-probe`](tests/programs/memory-probe/src/lib.rs): no SDK, forty lines) that reads the last byte of an account, the byte after it, the room, writes into it, grows, and does the same through the system calls that copy and fill, on an account of its own, the same passed read-only, and another program's: 48 transactions, and `make oracle` requires every line to match Agave with accounts mapped that way. One transaction in 240,000 blocks depended on it.

### The programs every chain starts with

A few programs are not deployed by anyone: they are part of the runtime. Some are native code in the validator, and are written here in Lean ([`lib/Solana/Native.lean`](lib/Solana/Native.lean)). Others used to be and are bytecode today; those run here from the files in [`programs/`](programs/), the same files a validator runs.

| program | here it is | what it does |
|---|---|---|
| System | Lean | creates accounts, moves lamports, assigns owners; addresses derived from a base key and a seed; nonce accounts |
| Loader (upgradeable) | Lean | uploads code into buffers; deploys, upgrades, extends and closes programs; hands them to another authority or makes them immutable |
| Compute budget | Lean | unit limit, unit price, heap size |
| Ed25519 | Lean | checks signatures listed in its instruction |
| Vote | Lean | vote accounts: setting one up, new voters (with a BLS key and a proof of holding it) and withdrawers, the node, commissions and who collects them, withdrawals |
| ZK ElGamal proof | Lean | checks proofs about encrypted token balances, twelve kinds of them |
| Stake | bytecode, `programs/` | stake accounts: create, authorize, split, withdraw, delegate |
| Address lookup table | bytecode, `programs/` | the tables version 0 transactions take accounts from |
| Config | bytecode, `programs/` | small records guarded by a list of signers |

Two of these change what the rest can do:

- **Nonce accounts** let a transaction outlive its blockhash. A transaction normally names a recent blockhash and is dead a minute later. One that names the value stored in a nonce account, and advances that nonce as its first instruction, is valid whenever it is sent, once. If the rest of it fails, the fee is taken and the nonce still moves on, so it cannot be replayed.
- **The loader** means programs come from transactions, as they do on chain: [`tests/builtins.lean`](tests/builtins.lean) uploads a program 900 bytes at a time, deploys it, calls it, upgrades it to different code, hands it to another key and extends it. A program becomes callable in the slot after it is deployed, and the bank runs it from its account.

```console
$ ./build/tests/builtins
…
create a buffer: success, fee 10000, 2520 units
write piece 0 into a buffer: success, fee 5000, 2370 units
write piece 1 into a buffer: success, fee 5000, 2370 units
deploy the program: success, fee 10000, 2670 units
call the deployed program: success, fee 10000, 345 units
upgrade the program: success, fee 5000, 2370 units
call the upgraded program: success, fee 5000, 152 units
hand the program to alice: success, fee 5000, 2370 units
the old authority extends it: InstructionError(0, IncorrectAuthority), fee 5000, 2370 units
alice extends it: success, fee 10000, 2520 units
…
```

That test is 49 transactions across the system program, config, lookup tables (including a version 0 transaction that pays an address through a table, refused in the slot the address was added and accepted in the next), stake and the loader, and `make oracle` requires every line of it to match Agave. `leansol tx --programs programs/` makes the bytecode ones available from the command line.

**Vote accounts.** [`tests/vote.lean`](tests/vote.lean) sets a vote account up, hands it to a new withdrawer and to new voters (the epoch after the next leader schedule's, once per epoch), gives a voter a BLS key with the proof that its holder has the secret (a signature of the account's address and the key, checked with the same pairing that checks certificates, for 34,500 units), names an authority that is an address derived from a seed, changes the node and the commissions, and withdraws. Accounts untouched since before Alpenglow are still laid out as they were then, in two older ways; they are read as they are and rewritten in the present layout the first time something changes them, what lay beyond the shorter new form staying where it was. 68 transactions, and `make oracle` requires every line to match Agave run with mainnet's features.

**Proofs about encrypted balances.** Token accounts can keep their balances encrypted (confidential transfers), and whoever changes one must show, without revealing an amount, that the change is sound. The ZK ElGamal proof program checks those proofs, and is written here in 360 lines ([`lib/Solana/ZkProof.lean`](lib/Solana/ZkProof.lean)) on the Ristretto group already here: a key is one whose secret is known; a ciphertext holds zero; two ciphertexts, or a ciphertext and a commitment, hold the same amount; a fee is the stated percentage or the cap; a ciphertext readable by two or three keys is well formed; and up to eight committed amounts each fit in their bits (a Bulletproof over 64, 128 or 256 bits: one sum of several hundred points, 25 ms for 64 bits). The challenges come from Merlin transcripts ([`lib/Crypto/Merlin.lean`](lib/Crypto/Merlin.lean), 70 lines over Keccak's permutation). What a proof was about can be stored in an account for a later instruction to rely on, and the account closed again.

[`tests/zkproof.lean`](tests/zkproof.lean) checks proofs of all twelve kinds, made by the library the validators use, as made and with a bit changed, then stores, reads and closes contexts: 65 transactions, and `make oracle` requires every line to match Agave's own proof program. The first proofs it checked were mainnet's: a confidential withdrawal is what stopped the executor.

**Limits.**

- **The vote program keeps accounts, and no longer counts votes:** under Alpenglow votes are not transactions, and the instructions that carried them are refused, as on mainnet. So are the two things mainnet has not switched on: the second way of setting an account up, and a commission on block fees.
- **Not here:** the older ZK Token proof program and loader v4 (both switched off on mainnet), and two system calls (`sol_big_mod_exp`, `sol_get_fees_sysvar`).
- **Sysvars describe a chain at rest** unless you set them: one slot hash, no stake history.
- **No re-entrancy check:** a program calling back into one that is already running is not refused, as Agave mostly would.
- **The reference** for whole transactions is LiteSVM, a test harness built from Agave's own crates that reimplements a thin layer of the validator around them; programs, system calls and compute units below that layer are Agave's code itself. Where LiteSVM and a validator differ (it lets a program be called in the slot it was deployed), this follows the validator.
- Execution is local: nothing is deployed or sent.

### Checked against the shared conformance fixtures

Agave and Firedancer test their runtimes against one set of fixtures ([firedancer-io/test-vectors](https://github.com/firedancer-io/test-vectors)): an instruction, the accounts it sees and its budget, and what Agave did with them. [`conformance/Conformance.lean`](conformance/Conformance.lean) runs every instruction fixture through `Sbpf.execute`, the same code that replays mainnet, and compares the outcome, every account changed (lamports, owner, executable, data) and the compute units left. **All 47,071 agree** (test-vectors at 1c5e39d): the system program, compute budget, precompiles, ZK proofs, every loader, the vote program, and 3,399 sBPF programs of every version.

The fixtures are generated without sixteen features mainnet has turned on; fourteen cannot change what one instruction does (slot times, Alpenglow, version-1 transactions, block limits, fee and rent rates the fixture's own sysvars give), and the vote program's custom commission collector can be withheld (`Machine.withheld`) as they were made. Where a fixture leaves out a sysvar a chain always has, the program is run without it (`Sysvars.missing`).

Found and fixed through them:
- the loader finds relocations and symbols through the dynamic table (`DT_REL`, `DT_SYMTAB`), as Agave's does, not by section name;
- deploying, upgrading and extending a program checks what Agave's deployment loader checks: no system call it does not know or the features do not offer, no `sol_alloc_free_`, and only version 3 once that feature is on;
- the sysvar system calls refuse the first loader's programs, an address in the accounts' memory, and an address not aligned for the sysvar;
- a vote account's authorised voters are kept in order of epoch, as Agave holds them;
- a balance passing 64 bits fails; the rent-exempt minimum follows Agave's formula for any threshold; `sol_alt_bn128_compression` takes its little-endian forms.

```
make conformance VECTORS=path/to/test-vectors FEATURES=features.txt   # every feature Agave knows, one address a line
```

### Compile your own Lean

`leanc` is a general compiler for its [subset of Lean](#the-lean-you-can-write), not a one-program trick:

```lean
-- hello.lean
def greet (name : String) : String := s!"hello, {name}"

def main : IO Unit := do
  IO.println (greet "world")
```

```console
$ ./build/leanc -I rt -o hello hello.lean && ./hello
hello, world
$ file hello
hello: ELF 64-bit LSB executable, x86-64, version 1 (SYSV), statically linked, no section header
$ strace ./hello
execve("./hello", ["./hello"], ...)     = 0
mmap(NULL, 4194304, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0) = 0x7ef55fc00000
write(1, "hello, world\n", 13)          = 13
exit_group(0)                           = ?
```

Four syscalls, start to finish. There is no dynamic loader, no libc initialisation, nothing running that you did not write.

## Verify your Lean program

**Lean Verify** gives programs written in Lean the "verified" mark that Solscan and the Solana Explorer show for
programs whose source is public ([leanclient.app/verify](https://leanclient.app/verify)).

That mark comes from [solana-verify](https://github.com/solana-foundation/solana-verifiable-build): OtterSec's verifier
rebuilds a program from its repository in a Docker image and compares the result with the bytes on chain. It only
knows how to build Rust: it runs `cargo build-sbf`. The Lean Verify image (`ghcr.io/midtermdev/lean-verify:<Lean
version>`, built from [`verify/`](verify)) holds the official Lean toolchain and answers `cargo build-sbf` with your
repository's own build, so the same verifier rebuilds Lean programs. When that build checks your proofs
(`lake build`), a proof that fails leaves nothing to match.

From your program's repository (one image today, for Lean 4.36.0):

```sh
alias lean-verify='docker run --rm -u "$(id -u):$(id -g)" -v "$PWD:/build" ghcr.io/midtermdev/lean-verify:4.36.0'
lean-verify init my_program 'lake build && lake exe lean-svm build My.Program My.entrypoint -o "$OUT"'
lean-verify check <PROGRAM>      # builds here and compares with the chain, as the verifier will
git add verify && git commit -m "Lean Verify" && git push
```

`init` writes `verify/`: the build command (`build.sh`) and the two Cargo files solana-verify looks for, with no
Rust in them. When `check` finds the program on chain is this build, it prints the two commands that publish it,
for the [solana-verify CLI](https://github.com/solana-foundation/solana-verifiable-build) and the program's upgrade
authority: the first records the build on chain (a few thousandths of a SOL of rent), the second asks OtterSec's
verifier to repeat it. A minute or two later the program shows as verified; `lean-verify status <PROGRAM>` says
what the verifier says. [Lean AMM](https://github.com/MidTermDev/lean-amm) is verified by the same method, with its own earlier image.

The mark means one thing: the bytes on chain are exactly what the repository builds. It is not an audit and proves
nothing about the code. Proofs do that. If the build runs `lake build`, the theorems in the modules it builds are checked before
anything is compiled, and a failing one leaves no program to match.

## How it works

### 1. `leanc`: Lean → x86-64, with nothing in between

```mermaid
flowchart LR
    A[".lean files"] --> B["lexer + parser"]
    B --> C["elaborator<br/>(type checker)"]
    C --> D["inlining +<br/>constant folding"]
    D --> E["ownership analysis<br/>(last-use moves)"]
    E --> P["prover<br/>(checks that cannot fire)"]
    P --> F["x86-64 encoder"]
    F --> G["ELF writer"]
    G --> H["static executable"]
```

The official Lean compiler turns Lean into C and hands it to a C toolchain, which brings LLVM, a linker and libc along. `leanc` skips all of that: it reads Lean source and writes the bytes of an executable itself, instruction encodings, jump fix-ups, ELF program headers and all. No C is generated and no C toolchain runs at any point.

**"No dependencies" is meant literally:**

- The compiler binary itself is **freestanding**: it is `leanc`'s own output, its Lean source compiled by itself, a static ELF with no libc and no dynamic linker that reaches the kernel through raw syscalls (reading and writing files, mapping memory, exiting).
- Its output is **freestanding** too. There is no C runtime underneath compiled programs.
- The runtime is **written in Lean** ([`rt/Rt.lean`](rt/Rt.lean)) and compiled along with your program: the allocator, growable arrays, strings, printing, panics.
- **Building needs no C toolchain either.** A prebuilt `leanc` is checked in ([`bootstrap/`](bootstrap/)), so `make` goes from Lean source to executable with no compiler installed. It is the compiler's Lean source ([`leanc/Leanc`](leanc/Leanc)) compiled by itself: `make verify-seed` rebuilds it with itself and requires the same bytes, and `make ddc` rebuilds it with the official Lean toolchain alone, no seed involved, and requires the same bytes again. Its own behaviour, every command line and every error it reports, is pinned by [`tests/compiler`](tests/compiler), which `make test` runs.

Under the runtime sit a handful of **intrinsics** that `leanc` turns straight into instructions. In Lean they are ordinary `opaque` declarations:

```lean
@[extern "leanc_syscall"] opaque syscall (n a b c d e f : UInt64) : IO UInt64   -- syscall
@[extern "leanc_load64"]  opaque load64 (addr : UInt64) : IO UInt64            -- mov rax, [rax]
@[extern "leanc_copy"]    opaque copy (dst src n : UInt64) : IO Unit           -- rep movsb
@[extern "leanc_xadd64"]  opaque xadd64 (addr delta : UInt64) : IO UInt64      -- lock xadd
```

Everything else is built from those. `malloc` is thirty lines of Lean calling `mmap`.

**Functional code, in-place updates.** Lean values are immutable, yet `arr.set! i v` must not copy a megabyte array on every write. Lean's answer is reference counting: if you hold the only reference, the update happens in place. `leanc` implements the same idea. A backward liveness pass finds the last use of every variable and turns it into a *move*, so a loop like this mutates one buffer and never copies:

```lean
for i in [16:64] do
  w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
```

Destructuring a value you own hands you its fields for free, so the client's hash tables are plain immutable structures that are nonetheless updated in place. [`tests/inplace.lean`](tests/inplace.lean) fails if that ever regresses into copying.

**Small things that matter for crypto code.** `@[inline]` helpers are inlined and constant-folded, and the classic rotate idiom becomes one instruction:

```lean
@[inline] def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))
-- rotr e 6   compiles to:   mov rax, [rbp-80] ; ror eax, 6
```

**Registers, for the few values that matter.** Every local has a slot in the stack frame, and most stay there. The five busiest plain numbers of a function (counted with loops weighing more) live in registers instead, the callee-saved ones, so calls need no care; a value just written is not read back from memory; and `x := x.set! i v` on an array nobody else holds stores the element where it is. A loop with a hundred branches gives use counts that say little, so the program may say which values its inner loop turns on:

```lean
let mut pc := Fast.hotNat p.entry      -- keep this one in a register
```

**Vector instructions, defined in Lean.** [`lib/Fast.lean`](lib/Fast.lean) is a short list of functions that `leanc` knows by name and compiles to a few instructions each: reading a number of 2, 4 or 8 bytes from a byte array (one `mov`), the high half of a 64-bit product (one `mul`), and AVX-512 operations on a byte array treated as a file of 64-byte registers:

```lean
let f := Fast.add32x3 f 0 0 4 16     -- register 0 += register 4 + register 16, sixteen 32-bit numbers at once
let f := Fast.xorRor32 f 12 12 0 16  -- register 12 := (register 12 xor register 0) rotated right by 16
-- each compiles to:  vmovdqu64 zmm0,[..] ; vpaddd/vpxord zmm0,zmm0,[..] ; ... ; vmovdqu64 [..],zmm0
```

Each of them is also *defined* there, in plain Lean, and that definition is what it means: the official toolchain runs it, and [`tests/fast.lean`](tests/fast.lean) requires the instruction and the definition to agree, bit for bit. So the sixteen-way BLAKE3 in [`lib/Crypto/Blake3.lean`](lib/Crypto/Blake3.lean) is Lean like the rest, checked like the rest, and runs as `vpaddd` and `vprord`. Code asks `Fast.quick` whether the processor has the instructions and takes the portable path if not.

The same file holds the few other things the processor does better than compiled Lean, each defined and tested the same way: SHA-256's compression function by the SHA instructions (1.4 GB/s, where the compiled Lean manages 72 MB/s), comparing bytes and finding runs of zeros sixteen at a time. And it holds two doors out of the language, which in plain Lean lead nowhere: a table of answers worth remembering (`Fast.remembered`: nothing is ever remembered there, and the caller works the answer out again), and running machine code the program has written (`Fast.codeReserve`: it always declines there; see [Programs as machine code](#programs-as-machine-code)).

### 2. IPC on a raw futex

The client is several processes (see below). They communicate through single-producer/single-consumer rings in `MAP_SHARED` memory, set up before `fork`. Sending a message is a `rep movsb` into the ring plus one `lock xadd`. **No syscall happens unless the receiver is actually asleep**, and then it is exactly one `FUTEX_WAKE`.

There are no pipes, sockets, eventfds, semaphores or mutexes. The single kernel service used is the futex syscall, called by number:

```lean
def futexWait (addr expected timeoutMs : UInt64) : IO Unit := do
  ...
  let _ ← syscall 202 addr 0 expected (p + 24) 0 0     -- FUTEX_WAIT
```

The hard part of any such design is not losing a wake-up when the consumer decides to sleep at the same instant the producer publishes. Both sides follow a Dekker-style handshake in which each side's store is a *locked* instruction, so at least one of them always sees the other:

```
consumer                              producer
--------                              --------
xchg  sleeping := 1                   lock xadd  head += 1          (publish)
seq := load futexWord                 if load sleeping != 0:
if rings still empty:                     lock xadd  futexWord += 1
    futex_wait(futexWord, seq)            futex_wake(futexWord)
sleeping := 0
```

If the publish lands after the consumer's emptiness check, the producer is guaranteed to see `sleeping = 1`; it bumps the futex word, and the kernel refuses to sleep on the now-stale `seq`. If it lands before, the consumer's check finds the message. The whole mechanism is 180 lines: [`lib/Ipc.lean`](lib/Ipc.lean).

### 3. The client: tiles

Borrowing Firedancer's vocabulary, each job is a *tile*: one process, one responsibility, connected to its neighbours by rings.

```mermaid
flowchart LR
    NET(("UDP socket")) --> RX["net-rx"]
    RX -- ring --> V1["verify"]
    RX -- ring --> V2["verify"]
    RX -- ring --> V3["verify × N"]
    V1 -- ring --> G["gossip"]
    V2 -- ring --> G
    V3 -- ring --> G
    G -- ring --> TX["net-tx"]
    TX --> NET
    G -. "counters in a shared page" .-> S["supervisor + dashboard"]
```

| tile | what it does | file |
|---|---|---|
| **net-rx** | waits for datagrams ([how](#how-datagrams-move)), fans them out to the verify tiles | [`client/NetTiles.lean`](client/NetTiles.lean) |
| **verify** ×N | splits messages into records, runs Ed25519 on each, forwards only what verified | [`client/VerifyTile.lean`](client/VerifyTile.lean) |
| **gossip** | the protocol: identity, CRDS store, bloom filters, pull requests, pongs | [`client/GossipTile.lean`](client/GossipTile.lean) |
| **net-tx** | sleeps on its futex, sends what gossip queues, a batch at a time | [`client/NetTiles.lean`](client/NetTiles.lean) |
| **http** (optional) | serves `/metrics` and `/nodes.json` from the shared pages | [`client/HttpTile.lean`](client/HttpTile.lean) |
| **supervisor** | forks the tiles, watches them, draws the dashboard from shared counters | [`client/Main.lean`](client/Main.lean) |

#### Fixed memory, locked by the kernel

Each tile takes all its memory once, when it starts: one region (`Rt.arena`, mapped and touched at once),
from which the allocator carves everything the tile ever holds and to which it returns what is freed. The
rings between tiles are mapped and touched before the tiles start. Once a tile is set up, a seccomp filter
(`Sys.forbidNewMemory`) makes the kernel refuse it any new memory: `mmap`, `mremap` and `brk` fail. So a
tile's memory is fixed from its first moment and nothing it receives can make it grow; it can only run out,
which every table is sized not to: the gossip store holds at most 400,000 records, a follow tile at most 48
slots and 160 MiB of shreds (the oldest unfinished slot is given up first), the rings a fixed number of
messages. A shred costs at most one signature check and leaves no trace unless its slot's scheduled leader
signed it: a forged one cannot create a slot, move the follow tile's newest slot, or send it looking
through every key gossip knows. Lean's kernel checks that no array index in the source can be out of
bounds and no match can miss a case; overflow is ruled out by leanc's own prover, which is tested, not proven.

#### How datagrams move

Every UDP port, the node's and those of the vote service, repair and the executor's fetchers, is a [`Udp.Port`](lib/Net/Udp.lean), served one of three ways, chosen with `--net` for the node and automatically elsewhere:

- **io_uring** (the default; [`lib/Net/Uring.lean`](lib/Net/Uring.lean)). 64 receives always wait in the kernel, each with its own buffer; sends queue up and go together. One `io_uring_enter` passes any number of both.
- **system calls** (`--net socket`, and the fallback wherever the kernel forbids io_uring: a container's seccomp filter, `kernel.io_uring_disabled`, kernels before 5.11). One `recvfrom` or `sendto` a datagram.
- **AF_XDP** (`--net xdp`, experimental; [`lib/Net/Xdp.lean`](lib/Net/Xdp.lean)). A 25-instruction eBPF program, assembled in Lean, runs in the network card's driver. Unfragmented IPv4 UDP to the node's port goes into an AF_XDP socket on each of the card's receive queues; every other frame goes on to the kernel. Sends are whole Ethernet frames, with IPv4 and UDP checksums, to the gateway named by the kernel's own route and neighbour tables. Datagrams for anywhere else (loopback, the local network, other interfaces) go through the kernel socket, which stays bound beside it. Setting it up needs `CAP_NET_RAW`, `CAP_NET_ADMIN`, `CAP_BPF` and `CAP_IPC_LOCK`, all dropped once it is done.

AF_XDP is for a card dedicated to the validator. It copies frames out (`XDP_COPY`); zero-copy is not offered. **Zero-copy cut this project's server off the network twice:** on a ConnectX-6 Lx shared with other services, zero-copy sockets get receive queues of their own, which only steered traffic reaches. With all traffic spread over the card's queues as usual, the driver could not refill them, nothing reached the machine's network stack (SSH included) for nine minutes each time, and the hosting company rebooted it. If nothing arrives for 5 seconds, net-rx now takes the program off the card itself (`BPF_LINK_DETACH`), and net-tx sends through the kernel. The program is attached by a BPF link that this process holds, so it is gone when the node stops. The copying path is tested end to end over a virtual Ethernet pair in a network namespace, and has not been run on a physical card.

At this node's rates (about 12,000 datagrams a second in) the kernel's path costs it 14% of one core, so the gain is small here; it matters to a validator that leads slots or relays shreds at scale.

The split is also a security boundary: the gossip tile, which holds the identity key and the state, only ever sees input that a verify tile has authenticated.

The node table lives in the gossip tile. Other processes read it through a shared mapping guarded by a **seqlock**: the writer bumps a counter to an odd value, copies the table in, and bumps it again; a reader copies the table out and retries if the counter changed meanwhile. The writer never waits, which is the property you want when the writer is the protocol loop ([`client/Directory.lean`](client/Directory.lean)).

**Joining the cluster**, step by step:

1. **Find out who we are.** Entrypoints run an "IP echo" service on their gossip port. One small TCP exchange returns our public address and the cluster's *shred version* (50093 on mainnet at the time of writing), which every gossip message must match.
2. **Introduce ourselves.** A pull request carries our signed `ContactInfo` and a bloom filter describing the records we already hold, so peers send only what is missing. The record-hash space is split into partitions; each request covers one.
3. **Get challenged.** Before answering, a peer sends a `Ping` with a random token. We reply with a `Pong`: the SHA-256 of the token, signed. That proves the address is ours and not spoofed.
4. **Listen.** Pull responses arrive: `ContactInfo`, `SnapshotHashes`, `EpochSlots`, votes, duplicate-shred proofs. Each is a `CrdsValue`, a signature followed by data, owned by whichever key signed it.
5. **Verify, then believe.** The format is not self-delimiting, so [`lib/Solana/Crds.lean`](lib/Solana/Crds.lean) knows the layout of all 14 record types well enough to find each record's end and its owner's key. Then Ed25519, with the same strict rules validators use.

**What the numbers on the dashboard mean, and how far to trust them:**

- *Nodes in gossip* counts distinct identities with a validly signed `ContactInfo`. Each node vouches only for itself.
- *Chain tip (gossip)* is the third-highest slot among the snapshot announcements seen, so at least three different signers agree the chain is at least that far. In practice it trails the real tip by a few hundred slots at most. It is corroborated hearsay, **not** a verified ledger position.
- *Bad signatures* should sit at zero, and does. During development it briefly did not: 0.3% of records failed, all of one type. Python's Ed25519 accepted every one of them, which pointed at this repo's SHA-512, which had a padding bug for messages whose length is 112–119 mod 128. An all-lengths test now covers it. Real traffic is a good fuzzer.

## The Lean you can write

`leanc` compiles a deliberately small, first-order fragment of Lean 4. Everything in this repository stays inside it.

| | supported |
|---|---|
| **Definitions** | `def`, `partial def`, `structure` (with defaults), `inductive` (enums and constructors with fields), `abbrev` for types, `namespace` / `open` / `import`, `@[inline]`, `@[extern]` |
| **Types** | `Nat`, `UInt8/16/32/64`, `USize`, `Bool`, `Char`, `String`, `ByteArray`, `Array α`, `Vector α n` (an array of `n`, the length for proofs; of bytes, a `ByteArray`), `Option α`, `α × β`, `Unit`, structures, inductives, `IO α` |
| **Expressions** | function application, `if`, `match` (nested, multi-scrutinee, alternatives), `let` and destructuring `let`, `⟨…⟩`, `{ x := … }`, `{ s with … }`, `#[…]`, `a[i]!`, `s!"…{e}…"`, `x.f` method calls, `.ctor`, `|>.`, `<\|` |
| **`do` notation** | `let`, `let mut`, `←`, `(← e)`, reassignment, `if`/`unless`, `for x in [a:b]` / arrays / byte arrays, `while`, `repeat`, `break`, `continue`, `return`, `match`, in both `IO` and `Id.run do` |
| **Proofs** | `a[i]` and `a[i]'h` (the index proven in range), `a.set i v`, `if h : c`, `for h : i in [a:b]`, `while h : c`, `have`, `(by …)`, `theorem`, parameters that are propositions and implicit `{n : Nat}`: all checked by the official toolchain, all erased by `leanc`, which leaves out the check a proof makes unnecessary |
| **Library** | integer arithmetic, bit operations and conversions, `Array` and `ByteArray` basics, `String` basics, `IO.println`, `IO.sleep`, `IO.monoMsNow`, `IO.getRandomBytes`, … |

Not supported: type classes, polymorphic or higher-order functions, lambdas, dependent types (but for the lengths of `Vector`s), tactics outside proofs, `List`, exceptions, `return` inside a nested action `(← …)` and `break` or `continue` there of a loop outside it, and most of the standard library. Declarations `leanc` has no use for (`theorem`, `instance`, `deriving`) and `termination_by` / `decreasing_by` clauses are parsed and skipped, so files can carry proofs and instances for the official toolchain.

**Checks, and the proof that they cannot fire.** Compiled code guards every array access, every operation on `Nat` that could leave 64 bits, and the end of every `match`. [The prover](leanc/Leanc/Prove.lean) removes the guards it can prove are never needed, so that what is left out is left out on a proof and not on a hope. It walks each function the way it runs and keeps what is known on the path it is on as linear inequalities between values: an index was compared with a size, a loop counter is below its limit, an array that was only written to has kept its length. Loop invariants are found by trial (a counter only grows, an array does not shrink, a counter and an array's length keep their distance), and a guess the loop's body does not preserve is dropped. A check is proven when the facts together with its failure have no solution. With `--whole` the same is done between functions: what every caller passes, what a function returns, what every value of a structure keeps true of a field, each kept only if every call, every return and every place such a value is made upholds it.

```console
$ make
leanc: array accesses proven never to fail: 2663 of 2663 (by Lean's kernel: 2663)
leanc: Nat operations proven never to fail: 3169 of 3169 (by Lean's kernel: 324)
leanc: matches proven never to fail: 455 of 455 (by Lean's kernel: 455)
```

**Every check in the client is proven**, the runtime's included, and **every array index by a proof that Lean's kernel checks.** The source says, in Lean's own terms, why each access is in range: `a[i]` where a fact in scope bounds it (`for h : i in [0:n] do have : i < n := h.upper`, or `if h : 4 ≤ d.size ∧ o ≤ d.size - 4 then … d[o + 3] … else …`); `Vector α n` where the length is in the type (a BLS12-381 number is a `Vector UInt64 6`, BLAKE3's 80 vector registers a `Vector UInt8 5120`, and every register an AVX-512 operation names is proven inside it); a proof parameter where every caller knows the fact. `leanc` leaves out the check the proof makes unnecessary. `make` insists on a proof (`--proven "" --kernel ""`): a change with an index written without one does not build. Lean's kernel then checks those proofs when the official toolchain builds the repository (`lake build`, CI's "official Lean agrees" on every push to main). So no input can index out of bounds or miss a case. Overflow is ruled out by `leanc`'s own prover, which is tested, not proven. Its first theorems are in [`proofs/Leanc/`](proofs/Leanc/): the signed arithmetic is that of the integers, a sum of forms evaluates to the sum, one step of the elimination keeps only what follows from its rows, and the x86 encoders' bytes decode back to the instruction. The compiler holds part of its own source to the same bar: in the namespaces the Makefile's `KERNEL_NS` lists (the prover's linear arithmetic, the encoders, the byte and name tables, liveness, the program's tables, the ELF map), every index carries such a proof, and the compiler does not build without it.

Two kinds of check are left to more than the kernel. A `match` that misses a case is refused by Lean itself, and the kernel checks the function it compiles to. A `Nat` that could leave 64 bits is `leanc`'s own concern (Lean's `Nat` has no end): where the sum is an index the kernel proved below an array's size it fits, since no array is that large (324 of them); the other 2,845 are proven by `leanc`'s prover. Getting here meant writing the code so that what makes an access safe is in plain view: a length tested once where a record's size is known; one array of records where there were parallel arrays; fixed lengths in the type; table indices taken by the mask that defines them; counters and offsets from the wire in `UInt64`. Some of it came out faster: the Zstandard decoder up to twice as fast, BLAKE3 by a tenth to a quarter.

A proven check costs nothing at run time and is a statement about every run; one that is not proven stays in the program, as a check. Four options make that usable:

- `--kernel PREFIX` fails the build unless every index in the functions so named carries a proof for Lean's kernel (`""`: all of them).
- `--proven PREFIX` fails the build unless every check in the functions so named is proven, by the kernel or by `leanc`. The tests, which compile each function by itself, ask it of the rules for voting (`Voter.`), the BLS12-381 system calls (`BlsCalls.`) and the test of the proof forms (`KernelTest.`, kernel only).
- `--unproven PREFIX` lists the checks that are not proven, by file and line, which is how code gets from mostly proven to wholly.
- `--keep-checks` emits the proven checks all the same, with a panic of their own, so that a wrong proof, or code `leanc` compiled other than as written, would show. Every test and 300 blocks of mainnet run that way with none firing.

What stays trusted: that `leanc` compiles the code as Lean means it (which the tests compare against the official toolchain, and the replay against mainnet's bank hashes); that the official toolchain did check the proofs (CI); the raw loads and stores under the runtime (a few dozen lines of [`rt/Rt.lean`](rt/Rt.lean)); and running out of memory or stack, which no proof here covers.

**Where `leanc` deliberately differs from Lean:**

- **`Nat` is a 64-bit machine word.** Lean's `Nat` is unbounded. `leanc` never silently wraps it: addition, multiplication and shifts that would overflow *trap*, and subtraction truncates at zero as in Lean. So if a program runs without a "Nat overflow" panic, its `Nat` results are the ones Lean would compute.
- **No tail calls.** Recursion uses the machine stack and is not turned into a loop, so long-running loops should be `while`/`for`/`repeat`.
- **Panics abort.** `a[i]!` out of bounds stops the process with a message and line number. (Official Lean logs and continues with a default value.) Where `leanc` proves the index in range there is no check to fail.
- **`leanc` does not check proofs.** It is a compiler, not a kernel. Whether a file is valid Lean is for the official toolchain to say; this repo keeps that check one command away.

## Checked against the real Lean

A home-made compiler for a subset is only interesting if it agrees with the real thing, so the repository is *also* an ordinary Lake project:

```sh
make lean-check    # = lake build && tests/run.sh --oracle     (needs the official toolchain)
make oracle        # Agave's runtime and its BLS and ZK libraries must print what nine of the tests print  (needs Rust)
```

- **`lake build`** makes the official Lean 4 toolchain type-check every Lean file here: runtime, libraries, client. The whole client is accepted by both compilers from the same source.
- **Differential tests.** Each program in `tests/` is compiled by `leanc` and run; its output must equal `tests/expected/`, which was generated by running the same file under official Lean. They cover value semantics under aliasing, pattern matching, control flow, integer edge cases, SHA-2 at every message length from 0 to 300, Ed25519 signing and verification, lean-svm's programs in the sBPF virtual machine with Agave's compute-unit counts, three of them calling the SPL token programs, an Anchor program (as sBPF v0 and v3), one program compiled for every sBPF version, 1,500 random programs run as machine code and held to the interpreter, twenty whole transactions and 49 more through the built-in programs, all of whose output must also equal what Agave's runtime prints (but for one upgrade under SIMD-0433, which no Agave runtime that runs outside a validator has yet), the transaction wire format under fuzzing, and a fuzz run that throws 16,000 random and corrupted records at the wire parsers (which must neither crash nor disagree). Continuous integration runs both this and the plain build on every push.
- **External references.** The crypto is additionally checked against Python's `hashlib` and `cryptography`, RFC 8032 vectors, the cases Ethereum's clients test their alt_bn128 precompiles with, Poseidon's published values, P-256 signatures made by OpenSSL ([`tests/curves.lean`](tests/curves.lean)), the validators' BLS library for BLS12-381 ([`tests/bls.lean`](tests/bls.lean)), their ZK library and proof program for the proofs about encrypted balances ([`tests/zkproof.lean`](tests/zkproof.lean)), and, continuously, mainnet itself.

```console
$ make lean-check
Build completed successfully (142 jobs).
ok    anchor (official Lean agrees)
ok    basics (official Lean agrees)
ok    blake3 (official Lean agrees)
ok    block (official Lean agrees)
ok    bls (official Lean agrees)
ok    blscalls (official Lean agrees)
ok    builtins (official Lean agrees)
ok    cpi (official Lean agrees)
ok    curves (official Lean agrees)
ok    double (official Lean agrees)
ok    ed25519 (official Lean agrees)
ok    epoch (official Lean agrees)
ok    erasure (official Lean agrees)
ok    fast (official Lean agrees)
ok    footer (official Lean agrees)
ok    fuzz_wire (official Lean agrees)
ok    inplace (native only)
ok    ipc (native only)
ok    jit (official Lean agrees)
ok    kernel (official Lean agrees)
ok    memory (official Lean agrees)
ok    panic (aborted with a bounds panic, as it must)
ok    quic (official Lean agrees)
ok    sbpf (official Lean agrees)
ok    schedule (official Lean agrees)
ok    semantics (official Lean agrees)
ok    sha (official Lean agrees)
ok    sha_lengths (official Lean agrees)
ok    snapshot (official Lean agrees)
ok    store (native only)
ok    tables (official Lean agrees)
ok    text (official Lean agrees)
ok    transaction (official Lean agrees)
ok    txformat (official Lean agrees)
ok    versions (official Lean agrees)
ok    vote (official Lean agrees)
ok    voter (official Lean agrees)
ok    votes (official Lean agrees)
ok    voteservice (official Lean agrees)
ok    zkproof (official Lean agrees)
ok    zstd (official Lean agrees)
41 passed, 0 failed
```

The tests not marked "official Lean agrees" either use raw syscalls (`fork`, futexes), which exist only as machine code, or check behaviour specific to `leanc` (aborting on a bounds error, in-place updates).

## Numbers

Measured on one machine (Xeon Gold 5515+), single core unless noted. They are here to give a sense of scale, not as a benchmark suite.

| | |
|---|---|
| `leanc` source | about 10,000 lines of Lean, 2,500 of them the prover |
| `leanc` binary | 850 KB, static, compiled by itself |
| `leanc` compiling itself | 1.2 s, 32 MB |
| `leanc` compiling the client (`make`: every check proven, across functions) | 55 s, 97 MB |
| Runtime checks proven away | all of them: every array access (each by a proof Lean's kernel checks), every `Nat` operation, every match |
| `leansol` binary | about 2 MB, static (December 2026) |
| Ed25519 verification (Lean, compiled by `leanc`) | about 2,950 signatures/s per core |
| SHA-256 | about 1,360 MB/s by the processor's SHA instructions; 72 MB/s as Lean compiled by `leanc` |
| Zstandard decompression (Lean, compiled by `leanc`) | about 320 MB/s of output on snapshot-like data |
| Loading a snapshot: decompress, file, hash every account | 3 million accounts (3.65 GB) in 20 s with 16 workers |
| Mainnet's snapshot, from a validator, verified | 1,245,863,525 accounts (498 GiB unpacked) in 90 minutes; 241 GB on disk |
| An epoch's leader schedule (432,000 slots, 659 validators) | 15 ms |
| Replaying a mainnet block (about 270 transactions, 10 million compute units, 1,300 accounts changed) | **0.11 s**, signatures checked on three more cores (the chain: 0.2 s) |
| Executing the chain from a snapshot (`replay --live`) | varies with mainnet's load: 1.4 to 2.3 times the chain's pace while catching up (4 and 5 December 2026); at the tip, heavy blocks have taken about as long as the chain takes to make them |
| The turn of an epoch: 1.35 million stake accounts, their rewards, the next epoch's stakes | 21 s, once a day |
| The same with every program interpreted | 0.22 s |
| Translating a program into machine code | about 200 ns an instruction: 10 ms for Token-2022 (53,702 instructions, 1.7 MB of x86-64) |
| The same before the compiler had registers and vector instructions | 1.2 s |
| Checking a Groth16 proof (four pairings on alt_bn128) | about 40 ms (it was 0.5 s) |
| A multiplication modulo a 256-bit prime (Montgomery, four 64-bit words) | about 100 ns |
| Futex ring, two processes | 200,000 messages in 0.16 s |
| Mainnet, 45 s after start | 4,005 nodes, 40,119 signatures verified, 0 bad |
| Mainnet, steady state | about 12% of a core per verify tile, 7% for gossip; memory flat |

`leanc` generates simple code: values live in the stack frame, except the five busiest numbers of each function, which get registers. It is fast enough for this job, and nowhere near a production compiler. The same SHA-256 test takes the official Lean *interpreter* about 200 times longer, which is the only fair comparison available without pulling in a C toolchain.

## Repository map

```
bootstrap/leanc   the compiler, prebuilt: what `make` uses
leanc/            the compiler
  Leanc/            its source, in Lean, which the seed is compiled from by itself; native/ and official/
                    hold its host for leanc and for the official toolchain (`make ddc`)
    Lex Parse         Lean's grammar, including the column-sensitive parts
    Elab Inline       type checker; inlining and constant folding
    Live              ownership analysis: which uses can move instead of copy
    Prove Lin         which runtime checks can never fire, within functions and across them
    Gen Enc Elf       x86-64 encoder (with AVX-512 and SHA), registers, reference counting, ELF writer
rt/Rt.lean        the runtime, in Lean: allocator, arrays, strings, panics
lib/
  Fast.lean         what the compiler does in a few instructions, defined in Lean: wide loads, vector
                    operations, SHA-256; and the door to running machine code
  Double.lean       double-precision arithmetic in integers, for the one formula the chain computes in it
  Sys.lean          Linux syscalls: sockets, fork, mmap, futex, clocks
  Ipc.lean          futex-backed rings and counters in shared memory
  Crypto/           SHA-256, SHA-512, Ed25519 (field, curve, scalars, sign, verify) and Ristretto, Reed–Solomon,
                    BLAKE3, ChaCha20 as a random number generator, Keccak-256, secp256k1 key recovery,
                    Montgomery arithmetic, Poseidon, alt_bn128 (BN254) with its pairing, P-256 signatures, SipHash,
                    BLS12-381 with its pairing and the signatures that add up, Merlin transcripts,
                    HMAC and HKDF, AES-128-GCM, X25519
  Solana/           wire formats, all CRDS record layouts, gossip messages, hash tables,
                    the sBPF virtual machine (SbpfBase: loading, memory, accounts; Native: the
                    built-in programs; Sbpf: the interpreter; Jit: programs as x86-64), transactions, and the bank,
                    shreds and their recovery, entries and proof of history, repair, block checking,
                    snapshots (manifest, account files), the lattice hash, the accounts store,
                    the leader schedule, the footer's certificates, their check, and what they do to vote accounts,
                    the end of an epoch (stakes, rewards, the next epoch's budget),
                    the proofs of the ZK ElGamal proof program, BLS12-381 for programs,
                    votes and certificates, the rules for voting, the guard every vote passes,
                    and what the voting service decides
  Net/              IPv4 helpers, a DNS stub resolver, the TLS 1.3 handshake and QUIC connections
  Encoding/         hex, Base58, Base64, Zstandard decompression, tar
client/           the tiles, the dashboard, the JSON/Prometheus export, main
proofs/           theorems checked by Lean's kernel: the vote service's safety, liveness, DoS (Proofs/),
                    and the compiler's first (Leanc/): signed arithmetic, the prover's, the encoders
web/              the site leanclient.app: its pages and two small functions
verify/           Lean Verify: the image in which solana-verify builds Lean programs (Solscan's "verified")
deploy/           a systemd unit for a long-running node
tests/            programs + outputs produced by official Lean
  compiler/         the compiler's own command lines and the programs it must refuse, with what each prints
  blocks/           a block and a set of shreds from mainnet, as test input
  snapshots/        a snapshot written by Agave's test validator
  zstd/             files compressed by the reference zstd
  zkproofs.bin      proofs about encrypted balances, made by the validators' library
  programs/         on-chain programs as VM test inputs: lean-svm's, the SPL token programs,
                    and an Anchor program, a sysvar probe and a memory probe with their sources
  oracle/           runs the test scenarios on Agave's runtime (3.1), for comparison
  oracle-next/      the same source built against Agave 4.3, which runs sBPF v3, with the validators' BLS and ZK libraries
programs/         the built-in programs that are bytecode today: stake, config, address lookup table
examples/         shell scripts that drive `leansol run` and `leansol tx`
lakefile.toml     lets the official toolchain check all of the above
```

## Limits and roadmap

Being straightforward about what this is:

- **A small validator.** It verifies gossip; it receives and verifies every block; it holds mainnet's state as of a snapshot, verified account by account; and from there it [executes the chain](#execute-the-chain), block by block, to the bank hashes mainnet's leaders signed, through the turn of an epoch. It has [voted](#speak-to-validators) on mainnet, second votes included. [Block production](#leading) is written and tested on mainnet blocks; the public node has not yet had a leader slot.
- **It stops when it does not know.** Mainnet uses things no test set holds: a dozen of them stopped the executor in its first 47,000 blocks, five more in the next 250,000, and there will be more (and one feature the chain may turn on, block revenue shared with stakers, is not written yet: should it come, the executor names it and stops, and says so where the node and the site show its status). It stops at the first final block whose bank hash differs, with the state as last saved, rather than carry on wrong.
- **The executor is not part of the node yet.** The node saves verified blocks (`--spool`) and the executor is a second process reading them; transactions reach it from the node through a ring in shared memory. Its log of changes grows; `leansol replay --compact`, run with the executor stopped, keeps only the latest record of each account.
- **Translated programs are kept within a budget.** A program's machine code takes about 35 bytes for each sBPF instruction; it is kept within 256 MB, and code that runs least is given back and translated again if needed.
- **Gossip is listen-only.** It answers pings but does not serve pull requests or push records to others. (Shreds and repair are two-way: see [Verify blocks](#verify-blocks).)
- **A simple store.** Records are remembered by hash, up to 400,000; when that fills (every several minutes on mainnet) the hash set is flushed and refilled rather than aged out record by record. The node table survives the flush.
- **x86-64 Linux only.** The code generator and the syscall numbers are specific to it.
- **A subset of Lean.** No type classes or higher-order functions is a real restriction; the libraries here are written around it.
- **`Nat` is 64 bits** (overflow traps rather than wraps; see above).
- **Young code.** The compiler has been exercised by this repository's Lean and the test suite, not by years of users. The Ed25519 implementation is variable-time, which is fine for verifying public data and not what you want around long-lived secret keys.
- **The network moves.** Wire formats follow agave's current gossip code; when the protocol changes, this needs to follow.

## How this relates to lean-svm

toly's [lean-svm](https://github.com/aeyakovenko/lean-svm) compiles Lean 4 to Solana sBPF bytecode, with machine-checked proofs about its example programs and compiler passes. It is how you write on-chain programs in Lean.

This repository is the other side of that bytecode: the node, and now the machine that executes it. The two take different routes. lean-svm runs inside the official Lean toolchain and starts from Lean's own intermediate representation, which gives it all of Lean, proofs included. `leanc` has its own front end and needs no Lean installation, which is what lets everything here build from nothing, at the price of supporting only a subset of the language.

They meet at the `.so` file: lean-svm writes it, the virtual machine here runs it, and the test suite holds the two to the same compute-unit counts Agave produces.

## FAQ

**Can I write and deploy on-chain programs with this?**
Write them with [lean-svm](https://github.com/aeyakovenko/lean-svm), and run them locally with `leansol run`, including ones that use tokens. It can build, sign and apply transactions locally, but it does not send them: deploying needs the standard Solana tools.

**Is this the Lean theorem prover's language, or just "lean" as in small?**
Both. The client is written in Lean 4, the language of the theorem prover, and the result is also small: one static binary.

**Is there really no C toolchain involved?**
Not in building or running anything here: `make` uses the checked-in `leanc` binary, which compiles Lean straight to an ELF. The compiler's source is Lean too ([`leanc/Leanc`](leanc/Leanc)), and the checked-in binary is that source compiled by itself, so changing the compiler needs nothing but the repository (`make update-seed`; see [`bootstrap/`](bootstrap/)).

**Does anything here use the official Lean compiler or its runtime?**
No. `make` never touches them. The official toolchain is used only as an independent checker (`make lean-check`, `make ddc`), and is optional.

**Are there proofs?**
Yes. Every array access in the validator's source is proven in bounds, and the voting rules carry theorems: see [What is proven about it](#what-is-proven-about-it). The rest is tested, not proven.

**Is it safe to run?**
Run with no arguments, it opens one UDP socket, makes outbound connections to public Solana nodes, and writes nothing to disk. Loading state, executing and voting write to the folders you name (mainnet's state is about 240 GB). Your address becomes visible to the gossip network, as it does for any node.

## Funding

Development is funded through a token on Solana:

```
B2HU7PEkoKmhkMhfZa5tFN3YJdwLeLq6Fg85saoo111
```

It is used to raise funds for development and for creating full validators on this client.

## Acknowledgements

- toly, for the idea, for [lean-svm](https://github.com/aeyakovenko/lean-svm), whose programs the virtual machine here runs, and for [lean-svm-jit](https://github.com/aeyakovenko/lean-svm-jit), whose lazy, block-chaining translation and pick-two code cache the executor's translator now follows.
- [Firedancer](https://github.com/firedancer-io/firedancer), for the tile architecture this borrows its vocabulary from.
- [Agave](https://github.com/anza-xyz/agave), whose gossip implementation is the reference for the wire formats.
- [Lean 4](https://lean-lang.org), for a language worth writing a second compiler for.

## License

MIT. See [LICENSE](LICENSE).
