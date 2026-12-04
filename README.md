# mathoverflow-388593

Lean 4 / Mathlib formalization resolving MathOverflow question 388593, *Field
whose absolute Galois group is `Z_p`*
([mathoverflow.net/questions/388593](https://mathoverflow.net/questions/388593),
posed by `klmntn` on March 27, 2021), in the negative for every rational prime
`p`, and establishing an exact Galois-descent criterion together with a
characteristic and procyclic descent-spectrum dichotomy.

## Main Results

Let `ZHat = prod_q Z_q` denote the profinite completion of `Z` and call a field
`K` quasi-finite (`Mathoverflow388593.IsQuasiFiniteField K`) when its absolute
Galois group `G_K` is topologically isomorphic to `Multiplicative ZHat`. The
module `Mathoverflow388593.lean` proves:

1. **All-prime continuum disproof and complete rigidity**
   (`selfNormalizingZpSubgroup_closed_iso_and_selfNormalizing`,
   `selfNormalizingZpSubgroup_not_conj`,
   `rigidZpField_hasZpAbsoluteGaloisGroup`, `rigidZpField_isAutomorphismRigid`,
   `rigidZpField_nonisomorphic_continuum`,
   `rigidZpField_no_proper_galois_or_abelian_subfield`,
   `rigidZpField_no_quasiFinite_subfield_and_spectrum`,
   `all_primes_counterexample_mo388593`,
   `not_every_zp_field_has_quasiFinite_subfield`): for every prime `p`, there
   is a family `{L_{p,eps}}` indexed by `eps : Nat -> Bool` of pairwise
   non-isomorphic countable perfect subfields of `AlgebraicClosure Q`, realized
   as fixed fields of pairwise non-conjugate self-normalizing and
   self-centralizing closed `Z_p`-subgroups of `Gal(Qbar / Q)`, each satisfying
   `G_{L_{p,eps}} ~= Z_p`, trivial ring automorphism group, no proper Galois or
   abelian-Galois subfield, and no quasi-finite subfield (even without
   requiring algebraicity).
2. **Exact Galois-descent criterion and automorphism obstruction**
   (`zhat_closed_zp_subgroup_classification`,
   `not_nonempty_procyclicProduct_mulEquiv`, `not_nonempty_zp_mulEquiv_zhat`,
   `central_profinite_extension_iso_zhat`,
   `admitsAlgebraicQuasiFiniteSubfield_iff`,
   `quasiFiniteDescent_automorphism_obstruction`): a perfect field `L` with
   `G_L ~= Z_p` admits an algebraic quasi-finite subfield if and only if `L`
   contains a perfect subfield `K_0` such that `L / K_0` is Galois with
   `Gal(L / K_0) ~= prod_{q != p} Z_q` and `Gal(Lbar / L)` is central in
   `Gal(Lbar / K_0)`; consequently `prod_{q != p} Z_q` embeds into `Aut(L)` and
   `|Aut(L)| >= 2^(aleph_0)`.
3. **Schur-Taylor primes and twisted regular Kummer wreath-product collapse**
   (`schur_taylor_exists_prime_val_one`, `galois_pPrimary_lift`,
   `kummer_wreath_normalizer_collapse`,
   `nonempty_selfNormalizingZpSubgroupFamily`): elementary valuation-one prime
   selection for separable integer polynomials and finite-stage twisted regular
   Kummer wreath-product extensions `[E : Q] = [F : Q] * p^[F : Q]` producing
   simultaneous ramified (with normalizer projection collapsing into `<g>`) and
   split lifts.
4. **Characteristic and procyclic descent-spectrum dichotomy**
   (`procyclicDescentSpectrum_downward_closed`,
   `finiteField_isQuasiFiniteField`,
   `finiteFieldClosure_universal_quasiFinite_descent`,
   `finiteFieldClosure_exists_zp_field`,
   `charZero_exists_zp_field_with_quasiFinite_subfield`,
   `algebraicClosureRat_descent_spectrum_dichotomy`): downward closure of
   `S(L)`, universal quasi-finite descent and all-prime realizations (including
   `q = p`) inside `AlgebraicClosure (ZMod q)`, and simultaneous realization of
   the minimal spectrum `{{p}}` and maximal spectrum `{S : p in S}` inside
   `AlgebraicClosure Q` for every prime `p`.

All 25 exported theorems are sorry-free and depend only on the standard Lean
axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Repository Layout

- `Mathoverflow388593.lean` -- definitions and complete proofs.
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- statement-only
  challenge module, solution wrapper, and comparator configuration.
- `paper/mathoverflow_388593.tex`, `paper/mathoverflow_388593.pdf` -- companion
  AMS paper.
- `formalization.yaml` -- structured metadata and theorem alignment.
- `scripts/`, `test/`, `docbuild/` -- source hygiene, metadata validation, and
  documentation build configuration.

## Building and Verification

Using Lean `v4.35.0-rc2` (`lean-toolchain`) and Mathlib `v4.35.0-rc2`:

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache License 2.0 (`LICENSE`).
