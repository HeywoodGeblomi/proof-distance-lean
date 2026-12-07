# proof-distance-lean

A first, plain measurement of "how far apart are two proofs of one theorem" in Lean 4, motivated by
Nikolaou, *How Far Apart Are Two Proofs? Measuring Proof Dissimilarity in a Proof Kernel and in Lean/Mathlib*,
[arXiv:2611.31811](https://arxiv.org/abs/2611.31811) (23 Nov 2026). Same statement-and-kernel-check habit as
`vpvnp-axiom-check` and `a-to-ratio-lean`.

## Paper link to this work
- **Dependency-Jaccard** (Group 3, "Dependency & Resource", §4.3): Jaccard distance between *transitive dependency closures*. Our (c) "transitive" number is a Lean analogue of it (ours is a closure over constants in type+value, down to core Lean; the paper's closure is over lemmas plus foundation nodes, so not identical). Our (b) "direct" number is close to the paper's *Direct-premises* measure (Lean study; also used in §9 tables).
- **Axiom-profile**-style comparison: our (a) axiom-set number (the paper's Axiom-profile; the paper's Lean-study table lists Axiom-profile similarity 1.000 for every pair compared, i.e. it does not discriminate; same here).
- Properties P1–P10 (§5). Paper reports Dependency-Jaccard satisfies P1–P9 and partially P10 (score 9.5, Table 3).

## What was compared
Upstream: [HeywoodGeblomi/a-to-ratio-lean](https://github.com/HeywoodGeblomi/a-to-ratio-lean) @ `c9bc7a40a1e6e63f44ab0963dfdbe4f33e0c61be`.
It contains **one** proof per lemma, so **Proof B is ours** (`ProofB.lean`, clearly not from upstream).
- **Proof A** (upstream `Proof.lean`, unmodified, sha256 matches the frozen hashes): `unfold …; decide`
  (`Proof.lean:5-7` for `growthTwoToOne`, `Proof.lean:9-11` for `aTie`).
- **Proof B** (added by us, `ProofB.lean`): same unfolds, then `decide +kernel`.
Statements are upstream `Statement.lean` unchanged (sha256 `900e652d…`, equals `STATEMENT_FROZEN_v1.sha256`).
Files in `upstream/` are copied from that commit (author Heywood Geblomi).

Toolchain `leanprover/lean4:v4.35.0`, core only, no Mathlib.

## Checks (both pairs)
- Statements: syntactically equal (`Expr ==`) **and** defeq: true / true.
- Kernel: each theorem re-added under a fresh name through `Lean.addDecl`: accepted for A and B.
- `#print axioms` (all four): `[propext, Classical.choice, Quot.sound]`.

## Results (plain, first distance; Jaccard d = 1 − |A∩B|/|A∪B|)
| lemma | set | \|A\| | \|B\| | \|A∩B\| | \|AΔB\| | Jaccard d |
|---|---|---|---|---|---|---|
| growthTwoToOne | axioms | 3 | 3 | 3 | 0 | 0.000 |
| growthTwoToOne | direct constants | 46 | 35 | 34 | 13 | 0.277 |
| growthTwoToOne | transitive closure | 1912 | 1913 | 1912 | 1 | 0.00052 |
| aTie | axioms | 3 | 3 | 3 | 0 | 0.000 |
| aTie | direct constants | 42 | 3 | 2 | 41 | 0.953 |
| aTie | transitive closure | 1910 | 1911 | 1910 | 1 | 0.00052 |

growthTwoToOne, direct only-in-A (12): `Bool, Bool.true, Decidable.decide, Eq.refl, Int.instDecidableEq, ToyGeodesic.Z3.posB, ToyGeodesic.instDecidableEqZ3, instDecidableAnd, instDecidableEqBool, instDecidableEqList, instDecidableNot, of_decide_eq_true`; only-in-B (1): `ToyGeodesicB.growthTwoToOne._proof_1_1`.
Transitive only-in-A: none; only-in-B: that same auxiliary lemma. Full lists (aTie too) are in `raw_extract_output.txt`.

## Reading the numbers honestly
- Axiom distance is 0: both proofs have the same axioms. Axiom sets are coarse, they cannot see the difference at all. (Classical.choice/propext/Quot.sound come in via core's Int/decidability machinery, not via any choice made in these proofs.)
- Direct distance is large and mostly **bureaucracy**: `decide` leaves the `Decidable` instance in the term; `decide +kernel` hides it inside an auxiliary lemma `…_proof_1_1` (Lean abstracts the proof). For aTie, B's term is essentially a single reference to that aux lemma, hence d≈0.95.
- Transitive distance is ≈0: the closure runs through the aux lemma into the same instances, and ~1,900 shared core constants swamp the difference. This is a granularity effect (paper's P6 granularity robustness / §10 "granularity invariance"), not evidence the proofs are "the same idea"; they are in fact the same idea (brute-force evaluation by `decide`), differing only in who evaluates it.
- So one pair of near-identical proofs gives two measures disagreeing wildly (0.28/0.95 vs 0.0005) depending on closure depth. That is the point of the paper's advice to report a profile, not one number.
- n = 2 lemmas, 1 pair each. Our B is an author-chosen variant; this is not a property test.

## Reproduce
```
elan toolchain install leanprover/lean4:v4.35.0   # or let elan pick it from lean-toolchain
lake build ProofA ProofB
lake env lean Extract.lean > raw_extract_output.txt
(cd upstream && sha256sum Statement.lean Proof.lean)   # compare to a-to-ratio-lean's frozen hashes
```
`Extract.lean` provides `#extract tag A B`: statement check, kernel recheck, axioms, direct constants (`Expr.getUsedConstants` of the proof value), and full transitive closure over type+value.

## Next steps (tied to the paper)
1. P5/P6 tests: build E, E′ (extract lemma / abbreviation), E+ (finer) and a different proof G for a lemma, then check P1–P8 for our (b),(c) measures. The paper states these as testable conditions for safe optimization.
2. Cut the closure to project-local constants (exclude core/Mathlib) or use depth-bounded closure, plus Dependency-GED over the DAG.
3. Add a normal-form / term-size measure (Size-ratio, Rule-profile) to see syntax-level distance.
4. Need a pair with genuinely different mathematical content (e.g. `omega`/`simp` vs `decide`, or Mathlib theorems). Mathlib is not used here yet.
5. Caveat for any optimization use: Goodhart risk (§9.6 of the paper).

License: MIT for our files (`ProofB.lean`, `Extract.lean`, README); `upstream/` © Heywood Geblomi per the source repo (no license file there).

## Related repositories (archived)

- [proof-distance-explained](https://github.com/HeywoodGeblomi/proof-distance-explained): Plain-English note on the first proof-distance comparison from a-to-ratio-lean. Archived (read-only); folded here.
