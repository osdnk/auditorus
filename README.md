# AUDITORUS

This repository is the implementation accompanying the submission. It is a verifiable FHE scheme: the party that evaluates a TFHE program with functional bootstrapping proves that it evaluated the program correctly, and the verifier checks the proof against the ciphertexts of the statement. The proof system is built on the RoKoko lattice-based argument system, pinned in `Cargo.toml` to `github.com/lattice-arguments/rokoko` at rev `0ff9fa4`; the ring file `rings/n128_d4.toml` of that crate is selected through `ROKOKO_RING` in `.cargo/config.toml`.

## Requirements

- Nightly Rust, as pinned in `rust-toolchain.toml` (rustup selects it automatically).
- `.cargo/config.toml` builds with `-C target-cpu=native`, so the binary targets the machine it is built on.
- Everything runs on one thread.

## Running

The binary takes the number of bootstrappings (32, 64 or 128; 64 when omitted) and, optionally, `transfer`:

```
usage: vfhe [32 | 64 | 128] [transfer]
```

Repeated bootstrapping. One ciphertext is bootstrapped n times with the identity test polynomial, and one proof covers all n bootstrappings:

```
cargo run --release -- 32
cargo run --release -- 64
cargo run --release -- 128
```

Confidential transfer. An amount a moves from a sender balance s to a receiver balance r when a <= s. Each value is encrypted as n/4 base-4 digits, and the proved program has n bootstrappings in four blocks (compare, select, subtract, add):

```
cargo run --release -- 32 transfer
cargo run --release -- 64 transfer
cargo run --release -- 128 transfer
```

After a build, the binary also runs directly, e.g. `./target/release/vfhe 128 transfer`.

Keys and inputs come from a fixed seed. A run evaluates the program once without and once with witness traces, checks the decryptions, then proves and verifies. It prints:

- one line describing the instance: the bootstrapped value, or for the transfer the amount, the balances, the number of digits and the bootstrapping counts (the plain evaluation skips the last digit's bootstrapping in the subtract and add blocks, so it has n - 2);
- `circuit plain` and `circuit traces`: the evaluation time without and with traces;
- `prover` stage times: `place` (lay out the witness), `commit`, `outer` (sumcheck over the blind-rotation steps), `inner` (the remaining claims on the witness), `open` (the RoKoko round on the committed witness), `total`;
- `verifier` stage times: `outer`, `inner`, `open`, `total`;
- `proof <size> KB, accepted`. The verifier panics on a rejected proof, so this line appears only after verification passes.

## Tests

```
cargo test --release
```

## Source layout

- `src/main.rs`: command line; generates the keys and runs one of the two applications.
- `src/lib.rs`: the TFHE scheme: key generation (bootstrapping, key-switching and packing keys), encryption, decryption, key switch, modulus switch, blind rotation and functional bootstrapping.
- `src/params.rs`: TFHE parameters and gadget decompositions.
- `src/extension.rs`: the degree-256 TFHE ring as a degree-2 extension of RoKoko's degree-128 ring, with its arithmetic and batched dot products.
- `src/gadget.rs`: gadget decomposition into digits and a cutoff.
- `src/trace.rs`: a bootstrapping that also records its witness (key-switched ciphertext, modulus-switch lifts and bits, decomposition digits and cutoffs).
- `src/run.rs`: the two end-to-end runs: evaluate, check decryptions, prove, verify, print.
- `src/utils.rs`: timing and reporting helpers.
- `src/application/`: the two programs, repeated bootstrapping (`rounds.rs`) and the confidential transfer (`transfer/`; `pack.rs` builds the test vector of the select block from the comparison output).
- `src/proof/`: the argument: witness layout (`layout.rs`), RoKoko parameter sets (`instantiation.rs`), the outer sumcheck over the blind-rotation steps (`outer_sumcheck/`), the inner claims for wiring, CMux lowering, key switch, modulus switch and shortness (`inner_sumcheck/`), and the prover, verifier and transcript (`parties/`).
