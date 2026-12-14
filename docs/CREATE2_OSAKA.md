# CREATE2 target storage on Osaka

A target account with zero nonce and empty code does not collide merely because
its persistent storage is nonempty. Against Foundry v1.5.0 (`anvil --hardfork osaka`),
`CREATE2` accepts such a target, retains its balance, initializes persistent storage
to empty before executing initcode, and commits that empty storage when the constructor
returns successfully. Nonzero nonce or nonempty code still causes collision; collision
retains the target snapshot and increments the creator nonce.

The previous `Lambda` implementation applied the proposed EIP-7610 storage collision
condition unconditionally and retained old persistent storage in a newly created
account. Both behaviors disagree with Osaka execution. The fix in `EvmYul/EVM/Semantics.lean`
updates the shared creation path; it does not introduce a separate fork selector or
claim support for forks activating EIP-7610 storage collision rules.

Run the native regression checks in `Conform/Create2OsakaChecks.lean`:

```sh
lake build Conform.Create2OsakaChecks EvmYul.FFI.ffi:dynlib
dynlibs_raw="$(lake query libleanffi EvmYul.FFI.ffi:dynlib)"
mapfile -t dynlibs <<< "$dynlibs_raw"
lake env lean \
  --load-dynlib="${dynlibs[0]}" \
  --load-dynlib="${dynlibs[1]}" \
  --run Conform/Create2OsakaChecks.lean
```

The expected output is:

```text
Osaka CREATE2 storage reset and nonce/code collision checks passed:4
```

`Conform/Create2OsakaChecks.lean` uses creator `0x2001` (`8193`), salt `7`, and initcode
`600b380380600b5f395ff3`; the created address is
`0xe317ec6689ba1293927261f8acda33b2db0bb1ba`. The caller writes slot `7` from `23` to
`99` before `CREATE2`. The four target cases are storage-only, balance-only, nonce
collision, and code collision, each starting with balance `19`. Success leaves creator
and target nonces at `1`, empty target code and storage, and target balance `19`, while
retaining original transaction storage `σ₀` and recording `target` in `createdAccounts`.
Collision leaves `target` equal to its snapshot (`nonce`, `code`, `balance`, and slot `9`)
and excludes `target` from `createdAccounts`.

`Conform/Create2OsakaChecks.lean` imports `EvmYul.EVM.Semantics`, which transitively imports
`EvmYul.FFI.ffi` (`libleanffi` and `EvmYul.FFI.ffi:dynlib`), so both shared libraries are
passed via `--load-dynlib` when running under `lake env lean --run`. None of the four
checks invoke Python-backed precompiles, and no Python packages are required to build or
run `Conform/Create2OsakaChecks.lean`.
