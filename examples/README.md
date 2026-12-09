# Examples

Small, reproducible checks of the public artifact.

## Comparator

```sh
python3 scripts/check_comparator.py
```

Expected tail:

```text
PASS: all preprint paths, modules, declarations, and audits resolve
```

## Paper 06 transversality certificate

Requires `python-flint`.

```sh
python3 preprints/06_transversality/code/verify_transversality.py
```

Expected tail:

```text
ALL CERTIFICATES PASSED
```

## Lean theorem checks

From the repository root, with the artifact built:

```sh
cd lean
lake env lean ../examples/Check.lean
```

`examples/Check.lean` prints the types of the cyclotomic-prime lemma, its
transfer to a general number field, and the valuation base-change identity.

## Lean build

```sh
cd lean
lake exe cache get
lake build
```

The default globs cover the 42 content modules, the three standalone
`Dimension` modules, and the eight `Transversality/` modules.
`Core/HorizonParity.lean` is WIP and excluded.
