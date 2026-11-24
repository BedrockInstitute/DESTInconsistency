# Lean 4 formalization

Comprehension alone refutes every asymmetric formula (`diagonal`, with no mixed extensionality and no classical logic); classical ME + regular-parameter COMP has no model (`inconsistent`), and hence neither has full DEST. See `../pdf/dest-inconsistency.en.pdf`.

- `DESTInconsistency.lean`. Part I (syntax, the two readings, the axioms, asymmetry) and the statements in Part III are the trusted part. Part II is the proof; the file ends with `#print axioms`.
- `Intuitionistic.lean`. Additional code: ME + regular-parameter COMP has no model, without classical logic, with another variant of the ordinal formula (paper, Sections 2 and 6). Its trusted part is that of the main file without the classical hypothesis.
- `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`. The registration with [Palomar](https://palomar-registry.org/). `Challenge.lean` is verbatim the trusted part of `DESTInconsistency.lean`, with `sorry` in place of the three proofs; `Solution.lean` imports `DESTInconsistency`, which proves them. `lake comparator` checks that the statements agree, replays the proofs through Lean's kernel, nanoda and con-ron, and allows at most Lean's three standard axioms; `#print axioms` shows that the three theorems use none. (`permitted_axioms` must list the standard axioms: with an empty list the export omits `propext`, which the exported prelude declarations need, and nanoda stops.)
- `Probes.lean`. Sanity probes, not imported by the main file. They show three things:
  - ME together with the Russell instance has a one-point model;
  - ME plus comprehension without the regular-parameter condition is inconsistent;
  - comprehension with same-sided (non-crossed) faces is inconsistent by itself.
- Toolchain: `leanprover/lean4:v4.36.0-rc2`, pinned in `lean-toolchain`. The checks reported in the paper were run on v4.36.0, with the same results. The pin is rc2 because Palomar's Challenge renderer fails on v4.36.0 (PalomarSubmission issue #203). No Mathlib and no other dependency, so `lake-manifest.json` lists no packages. Every file uses Lean's module system (`module`, then `@[expose] public section`), as Palomar requires.

## Check

```
rm -rf .lake
lake build                                 # builds all three files and prints the #print axioms output
lake env leanchecker DESTInconsistency     # re-checks the compiled development
lake env leanchecker Intuitionistic        # the same for the additional file
lake comparator                            # Palomar's check; needs Linux and bubblewrap
```

On a machine without bubblewrap, `lake comparator --inadvisably-no-sandbox` runs the same check unsandboxed. It should end with `Your solution is okay!`.

Expected `#print axioms` output for the main file:

```
'DEST.diagonal' does not depend on any axioms
'DEST.inconsistent' does not depend on any axioms
'DEST.DEST_inconsistent' does not depend on any axioms
'DEST.inconsistent'' depends on axioms: [propext, Classical.choice, Quot.sound]
'DEST.DEST_inconsistent'' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`inconsistent` takes classical logic as the explicit hypothesis `∀ P : Prop, ¬¬P → P`. The primed theorems use Lean's built-in `Classical.byContradiction` instead.

Expected `#print axioms` output for `Intuitionistic.lean`:

```
'DEST.diagonal' does not depend on any axioms
'DEST.inconsistent' does not depend on any axioms
'DEST.DEST_inconsistent' does not depend on any axioms
```

The three main theorems were also re-checked with the independent kernel nanoda 0.4.17 (shipped with the toolchain as `nanoda_bin`), on an export made with `leanexport`, with no axioms permitted; so were the three theorems of `Intuitionistic.lean`.
