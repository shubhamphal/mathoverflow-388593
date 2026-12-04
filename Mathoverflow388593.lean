module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-!
# Self-normalizing `p`-adic absolute Galois groups and the failure of quasi-finite descent

We resolve MathOverflow question 388593 (posed by `klmntn`) in the negative for every prime `p`,
and establish a necessary and sufficient Galois-descent criterion together with a complete
characteristic and descent-spectrum dichotomy for perfect fields whose absolute Galois group is
topologically isomorphic to the additive group of `p`-adic integers `ℤ_[p]`.

## Main results

* `zhat_closed_zp_subgroup_classification`: Every closed subgroup of `Multiplicative ZHat`
  topologically isomorphic to `Multiplicative ℤ_[p]` equals `zhatPrimarySet p e` for a unique
  nonnegative integer `e`, and is contained in the open `ZHat`-isomorphic subgroup
  `zhatPrimaryComplementSet p e` with quotient `Multiplicative (PrimeComplement p)`.
* `not_nonempty_procyclicProduct_mulEquiv` and `not_nonempty_zp_mulEquiv_zhat`: Prime-divisibility
  obstruction ruling out abstract group isomorphisms between `ProcyclicProduct S₁` and
  `ProcyclicProduct S₂` whenever `S₂ \ S₁` contains a prime, and in particular between `ℤ_[p]` and
  `ZHat`.
* `central_profinite_extension_iso_zhat`: Every compact Hausdorff profinite-quotient central
  extension of `Multiplicative (PrimeComplement p)` by `Multiplicative ℤ_[p]` splits topologically
  as `Multiplicative ZHat`.
* `admitsAlgebraicQuasiFiniteSubfield_iff` and `quasiFiniteDescent_automorphism_obstruction`:
  A perfect field `L` with `G_L ≃ₜ* Multiplicative ℤ_[p]` contains a quasi-finite subfield over
  which `L` is algebraic if and only if `L` is Galois of group `Multiplicative (PrimeComplement p)`
  over a perfect subfield `K₀` whose absolute Galois group centralizes `G_L`; in particular `Aut(L)`
  embeds `Multiplicative (PrimeComplement p)` and has at least continuum cardinality.
* `schur_taylor_exists_prime_val_one`, `galois_pPrimary_lift`, and
  `kummer_wreath_normalizer_collapse`: Elementary Schur-Taylor prime selection and twisted regular
  Kummer wreath-product construction collapsing normalizers onto `⟨g⟩` while providing both
  order-raising and order-preserving lifts over any finite Galois extension of `ℚ` containing a
  primitive `p`-th root of unity.
* `rigidZpField` and `all_primes_counterexample_mo388593`: For every prime `p`, a continuum family
  `{rigidZpField p ε}_{ε : ℕ → Bool}` of pairwise non-isomorphic countable perfect subfields of
  `AlgebraicClosure ℚ` with `G_L ≃ₜ* Multiplicative ℤ_[p]`, trivial automorphism group, no proper
  subfield with Galois closure `L` or abelian absolute Galois group, no quasi-finite subfield, and
  singleton procyclic descent spectrum `{{p}}`, refuting MathOverflow 388593.
* `finiteField_isQuasiFiniteField`, `finiteFieldClosure_universal_quasiFinite_descent`,
  `finiteFieldClosure_exists_zp_field`, `charZero_exists_zp_field_with_quasiFinite_subfield`, and
  `algebraicClosureRat_descent_spectrum_dichotomy`: Positive-side dichotomy in every prime
  characteristic `q` (inside `AlgebraicClosure (ZMod q)`) and in characteristic `0` (inside
  `AlgebraicClosure ℚ`).
-/

@[expose] public section

namespace Mathoverflow388593

/-- Canonical `Fact` instance synthesizing primality for elements of `{p : ℕ // Nat.Prime p}`. -/
instance instFactPrimeSubtype (p : {p : ℕ // Nat.Prime p}) : Fact p.1.Prime :=
  ⟨p.2⟩

/-- Canonical `Fact` instance synthesizing primality for prime subtypes filtered by a predicate. -/
instance instFactFilteredPrimeSubtype {P : ℕ → Prop} (q : {q : ℕ // Nat.Prime q ∧ P q}) :
    Fact q.1.Prime :=
  ⟨q.2.1⟩

/-- The profinite completion of `ℤ`, realized as the product `∏_q ℤ_[q]` over all primes `q`. -/
abbrev ZHat : Type :=
  ∀ p : {p : ℕ // Nat.Prime p}, PadicInt p.1

/-- The prime-to-`p` factor `∏_{q ≠ p} ℤ_[q]` of `ZHat` for a natural number `p`. -/
abbrev PrimeComplement (p : ℕ) : Type :=
  ∀ q : {q : ℕ // Nat.Prime q ∧ q ≠ p}, PadicInt q.1

/-- The procyclic Sylow product `∏_{q ∈ S} ℤ_[q]` indexed by the primes lying in `S ⊆ ℕ`. -/
abbrev ProcyclicProduct (S : Set ℕ) : Type :=
  ∀ q : {q : ℕ // Nat.Prime q ∧ q ∈ S}, PadicInt q.1

/-- The closed `ℤ_[p]`-slice `p^e ℤ_[p] × ∏_{q ≠ p} {0}` inside `Multiplicative ZHat`. -/
def zhatPrimarySet (p : ℕ) [hp : Fact p.Prime] (e : ℕ) : Set (Multiplicative ZHat) :=
  {g | ((p : PadicInt p) ^ e ∣ Multiplicative.toAdd g ⟨p, hp.out⟩) ∧
    ∀ q : {q : ℕ // Nat.Prime q}, q.1 ≠ p → Multiplicative.toAdd g q = 0}

/-- The open index-`p^e` subgroup `p^e ℤ_[p] × ∏_{q ≠ p} ℤ_[q]` inside `Multiplicative ZHat`. -/
def zhatPrimaryComplementSet (p : ℕ) [hp : Fact p.Prime] (e : ℕ) : Set (Multiplicative ZHat) :=
  {g | (p : PadicInt p) ^ e ∣ Multiplicative.toAdd g ⟨p, hp.out⟩}

/-- A field `K` is quasi-finite if its absolute Galois group is topologically isomorphic to
`Multiplicative ZHat`. -/
def IsQuasiFiniteField (K : Type) [Field K] : Prop :=
  Nonempty (Field.absoluteGaloisGroup K ≃ₜ* Multiplicative ZHat)

/-- A field `L` has `p`-adic absolute Galois group if `Field.absoluteGaloisGroup L` is
topologically isomorphic to `Multiplicative (PadicInt p)`. -/
def HasZpAbsoluteGaloisGroup (p : ℕ) [Fact p.Prime] (L : Type) [Field L] : Prop :=
  Nonempty (Field.absoluteGaloisGroup L ≃ₜ* Multiplicative (PadicInt p))

/-- A field `K` has procyclic spectrum group `S` if its absolute Galois group is topologically
isomorphic to `Multiplicative (ProcyclicProduct S)`. -/
def HasProcyclicSpectrumGroup (S : Set ℕ) (K : Type) [Field K] : Prop :=
  Nonempty (Field.absoluteGaloisGroup K ≃ₜ* Multiplicative (ProcyclicProduct S))

/-- A field `L` admits an algebraic quasi-finite subfield if some `K : Subfield L` satisfies
`Algebra.IsAlgebraic (↥K) L` and `IsQuasiFiniteField (↥K)`. -/
def AdmitsAlgebraicQuasiFiniteSubfield (L : Type) [Field L] : Prop :=
  ∃ K : Subfield L, Algebra.IsAlgebraic (↥K) L ∧ IsQuasiFiniteField (↥K)

/-- A field `L` admits a central prime-to-`p` complement descent if `L` is Galois over a perfect
subfield `K` with `Gal(L/K) ≃ₜ* Multiplicative (PrimeComplement p)` such that the fixing subgroup
of `L` in `Gal(AlgebraicClosure L / K)` lies in the center of `Gal(AlgebraicClosure L / K)`. -/
def AdmitsCentralPrimeComplementDescent (p : ℕ) (L : Type) [Field L] : Prop :=
  ∃ K : Subfield L,
    PerfectField (↥K) ∧
    IsGalois (↥K) L ∧
    Nonempty ((L ≃ₐ[↥K] L) ≃ₜ* Multiplicative (PrimeComplement p)) ∧
    ∀ σ τ : AlgebraicClosure L ≃ₐ[↥K] AlgebraicClosure L,
      (∀ x : L, σ (algebraMap L (AlgebraicClosure L) x) = algebraMap L (AlgebraicClosure L) x) →
        σ * τ = τ * σ

/-- A field `L` is automorphism-rigid if its only ring automorphism is the identity. -/
def IsAutomorphismRigid (L : Type) [Field L] : Prop :=
  ∀ φ : L ≃+* L, φ = RingEquiv.refl L

/-- The procyclic descent spectrum of `L`: all sets `S` of primes such that `L` is algebraic over a
subfield `K` whose absolute Galois group is topologically isomorphic to
`Multiplicative (ProcyclicProduct S)`. -/
def ProcyclicDescentSpectrum (L : Type) [Field L] : Set (Set ℕ) :=
  {S | (∀ q ∈ S, Nat.Prime q) ∧
    ∃ K : Subfield L, Algebra.IsAlgebraic (↥K) L ∧ HasProcyclicSpectrumGroup S (↥K)}

/-- A subgroup `H` of a group `G` is self-normalizing if `N_G(H) = H`. -/
def IsSelfNormalizingSubgroup {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  Subgroup.normalizer (H : Set G) = H

/-- A subgroup `H` of a group `G` is self-centralizing if `C_G(H) ≤ H`. -/
def IsSelfCentralizingSubgroup {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  Subgroup.centralizer (H : Set G) ≤ H

/-! ### Part I: `p`-adic arithmetic, closed `ℤ_[p]`-subgroups of `ZHat`, and central splitting -/

/-- Transport along an equality of prime indices for `PadicInt`. -/
private def padicCast {a b : ℕ} [ha : Fact a.Prime] [hb : Fact b.Prime] (h : a = b) :
    PadicInt a → PadicInt b :=
  fun x => by
    subst h
    exact x

private lemma padicCast_rfl {a : ℕ} [Fact a.Prime] (x : PadicInt a) :
    padicCast rfl x = x :=
  rfl

/-- Fast coordinate projection continuity on `Multiplicative (∀ i, PadicInt (f i))`. -/
private lemma continuous_mult_coord {ι : Type*} {f : ι → ℕ} [∀ i, Fact (f i).Prime] (i : ι) :
    Continuous (fun g : Multiplicative (∀ j : ι, PadicInt (f j)) =>
      Multiplicative.toAdd g i) :=
  (continuous_apply (A := fun j : ι => PadicInt (f j)) i).comp continuous_toAdd

/-- Upgrade a continuous bijective `MonoidHom` from a compact group to a Hausdorff group into a
topological group isomorphism `G ≃ₜ* H`. -/
private noncomputable def continuousMulEquivOfBijective {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [CompactSpace G] [T2Space H]
    (f : G →* H) (hbij : Function.Bijective f) (hcont : Continuous f) : G ≃ₜ* H :=
  let meq : G ≃* H := MulEquiv.ofBijective f hbij
  let homeo : G ≃ₜ H := Continuous.homeoOfEquivCompactToT2 (f := meq.toEquiv) hcont
  { meq with
    continuous_toFun := hcont
    continuous_invFun := homeo.continuous_invFun }

/-- Openness of fibers of `PadicInt.toZModPow n : ℤ_[p] →+* ZMod (p ^ n)`. -/
private lemma isOpen_padicInt_toZModPow_fiber (p : ℕ) [hp : Fact p.Prime] (n : ℕ)
    (y : ZMod (p ^ n)) :
    IsOpen ((PadicInt.toZModPow (p := p) n) ⁻¹' {y}) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  rw [Metric.mem_nhds_iff]
  refine ⟨(p : ℝ) ^ (-(n : ℤ)), zpow_pos (by exact_mod_cast hp.out.pos) _, fun w hw => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hmem : w - z ∈ Ideal.span {(p : PadicInt p) ^ n} :=
    (PadicInt.norm_le_pow_iff_mem_span_pow (w - z) n).mp hw.le
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
  change PadicInt.toZModPow n w = y
  have hzy : PadicInt.toZModPow n z = y := hz
  exact hmem.trans hzy

/-- Closedness of fibers of `PadicInt.toZModPow n : ℤ_[p] →+* ZMod (p ^ n)`. -/
private lemma isClosed_padicInt_toZModPow_fiber (p : ℕ) [Fact p.Prime] (n : ℕ)
    (y : ZMod (p ^ n)) :
    IsClosed ((PadicInt.toZModPow (p := p) n) ⁻¹' {y}) := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  refine Filter.mem_of_superset
    ((isOpen_padicInt_toZModPow_fiber p n (PadicInt.toZModPow n z)).mem_nhds rfl)
    fun w hw hwy => hz ?_
  have hwz : PadicInt.toZModPow n w = PadicInt.toZModPow n z := hw
  exact hwz.symm.trans hwy

/-- Any natural number not divisible by a prime `p` has unit norm `1` in `ℤ_[p]`. -/
private lemma padicInt_norm_natCast_of_not_dvd {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    (hm : ¬ p ∣ m) : ‖(m : PadicInt p)‖ = 1 := by
  have hle : ‖(m : PadicInt p)‖ ≤ 1 := PadicInt.norm_le_one (m : PadicInt p)
  rcases lt_or_eq_of_le hle with hlt | heq
  · exfalso
    have hdvd : (p : PadicInt p) ∣ (m : PadicInt p) :=
      (PadicInt.norm_lt_one_iff_dvd (m : PadicInt p)).mp hlt
    have hmem : (m : PadicInt p) ∈ Ideal.span {(p : PadicInt p) ^ 1} := by
      rw [pow_one, Ideal.mem_span_singleton]
      exact hdvd
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_natCast] at hmem
    have hd1 : p ^ 1 ∣ m := (ZMod.natCast_eq_zero_iff m (p ^ 1)).mp hmem
    rw [pow_one] at hd1
    exact hm hd1
  · exact heq

/-- Any natural number not divisible by `p` is a unit in `ℤ_[p]`. -/
private lemma padicInt_isUnit_natCast_of_not_dvd {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    (hm : ¬ p ∣ m) : IsUnit (m : PadicInt p) :=
  PadicInt.isUnit_iff.mpr (padicInt_norm_natCast_of_not_dvd hm)

/-- Powers `(p : ℤ_[p]) ^ n * z` tend to `0` as `n → ∞` for every `z : ℤ_[p]`. -/
private lemma padicInt_tendsto_p_pow_mul (p : ℕ) [hp : Fact p.Prime] (z : PadicInt p) :
    Filter.Tendsto (fun n : ℕ => ((p : PadicInt p) ^ n) * z) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hinv_nn : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt (lt_trans zero_lt_one hp1))
  have htend : Filter.Tendsto (fun n : ℕ => ((p : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn hinv_lt
  rcases (Metric.tendsto_atTop.mp htend) ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_zero_right, norm_mul, norm_pow, PadicInt.norm_p]
  have hle : ((p : ℝ)⁻¹) ^ n * ‖z‖ ≤ ((p : ℝ)⁻¹) ^ n :=
    mul_le_of_le_one_right (pow_nonneg hinv_nn n) (PadicInt.norm_le_one z)
  have hlt : ((p : ℝ)⁻¹) ^ n < ε := by
    have h0 := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hinv_nn n)] at h0
  exact lt_of_le_of_lt hle hlt

/-- If `(m : ℤ_[p]) ^ n * z → 0` for `m` not divisible by `p`, then `z = 0`. -/
private lemma padicInt_eq_zero_of_tendsto_coprime_pow_mul {p m : ℕ} [Fact p.Prime]
    (hm : ¬ p ∣ m) {z : PadicInt p}
    (ht : Filter.Tendsto (fun n : ℕ => ((m : PadicInt p) ^ n) * z) Filter.atTop (nhds 0)) :
    z = 0 := by
  by_contra hz
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rcases (Metric.tendsto_atTop.mp ht) ‖z‖ hpos with ⟨N, hN⟩
  have h0 := hN N (le_refl N)
  rw [dist_zero_right, norm_mul, norm_pow, padicInt_norm_natCast_of_not_dvd hm, one_pow,
    one_mul] at h0
  exact lt_irrefl ‖z‖ h0

/-- The natural numbers are dense in `ℤ_[p]` via `PadicInt.appr`. -/
private lemma padicInt_tendsto_appr {p : ℕ} [Fact p.Prime] (z : PadicInt p) :
    Filter.Tendsto (fun n : ℕ => (z.appr n : PadicInt p)) Filter.atTop (nhds z) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hinv_nn : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt (lt_trans zero_lt_one hp1))
  have htend : Filter.Tendsto (fun n : ℕ => ((p : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn (inv_lt_one_of_one_lt₀ hp1)
  rcases (Metric.tendsto_atTop.mp htend) ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hmem : z - (z.appr n : PadicInt p) ∈ Ideal.span {(p : PadicInt p) ^ n} := z.appr_spec n
  have hle : ‖z - (z.appr n : PadicInt p)‖ ≤ (p : ℝ) ^ (-(n : ℤ)) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow (z - (z.appr n : PadicInt p)) n).mpr hmem
  have hpow : (p : ℝ) ^ (-(n : ℤ)) = ((p : ℝ)⁻¹) ^ n := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [hpow] at hle
  have hlt : ((p : ℝ)⁻¹) ^ n < ε := by
    have h0 := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hinv_nn n)] at h0
  exact lt_of_le_of_lt hle hlt

/-- Every continuous multiplicative homomorphism between distinct `p`-adic and `q`-adic integer
groups is trivial. -/
private lemma continuous_mulHom_padicInt_eq_one_of_ne {p q : ℕ} [hp : Fact p.Prime]
    [hq : Fact q.Prime] (hne : q ≠ p)
    (f : Multiplicative (PadicInt p) →* Multiplicative (PadicInt q)) (hf : Continuous f) :
    ∀ x : Multiplicative (PadicInt p), f x = 1 := by
  intro x
  have hnotdvd : ¬ q ∣ p := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp hd)
  have ht1 : Filter.Tendsto
      (fun n : ℕ => Multiplicative.ofAdd (((p : PadicInt p) ^ n) * Multiplicative.toAdd x))
      Filter.atTop (nhds 1) :=
    padicInt_tendsto_p_pow_mul p (Multiplicative.toAdd x)
  have ht2 : Filter.Tendsto
      (fun n : ℕ => f (Multiplicative.ofAdd (((p : PadicInt p) ^ n) * Multiplicative.toAdd x)))
      Filter.atTop (nhds 1) := by
    simpa [Function.comp_def, map_one] using (hf.tendsto 1).comp ht1
  have heq : ∀ n : ℕ,
      Multiplicative.toAdd
        (f (Multiplicative.ofAdd (((p : PadicInt p) ^ n) * Multiplicative.toAdd x))) =
        ((p : PadicInt q) ^ n) * Multiplicative.toAdd (f x) := by
    intro n
    have hpow : Multiplicative.ofAdd (((p : PadicInt p) ^ n) * Multiplicative.toAdd x) =
        x ^ (p ^ n) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, Nat.cast_pow]
    rw [hpow, map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_pow]
  have ht3 : Filter.Tendsto
      (fun n : ℕ => ((p : PadicInt q) ^ n) * Multiplicative.toAdd (f x))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto
        (fun n : ℕ => Multiplicative.toAdd
          (f (Multiplicative.ofAdd (((p : PadicInt p) ^ n) * Multiplicative.toAdd x))))
        Filter.atTop (nhds 0) := ht2
    simpa [heq] using h0
  apply Multiplicative.toAdd.injective
  exact padicInt_eq_zero_of_tendsto_coprime_pow_mul hnotdvd ht3

/-- Every continuous multiplicative endomorphism of `Multiplicative ℤ_[p]` is scalar multiplication
by `toAdd (f (ofAdd 1))`. -/
private lemma continuous_mulHom_padicInt_self {p : ℕ} [Fact p.Prime]
    (f : Multiplicative (PadicInt p) →* Multiplicative (PadicInt p)) (hf : Continuous f)
    (z : PadicInt p) :
    Multiplicative.toAdd (f (Multiplicative.ofAdd z)) =
      z * Multiplicative.toAdd (f (Multiplicative.ofAdd 1)) := by
  set a : PadicInt p := Multiplicative.toAdd (f (Multiplicative.ofAdd 1))
  have hnat : ∀ m : ℕ,
      Multiplicative.toAdd (f (Multiplicative.ofAdd (m : PadicInt p))) = (m : PadicInt p) * a := by
    intro m
    have hm : Multiplicative.ofAdd (m : PadicInt p) =
        (Multiplicative.ofAdd (1 : PadicInt p)) ^ m := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, nsmul_eq_mul, mul_one]
    rw [hm, map_pow, toAdd_pow, nsmul_eq_mul]
  have hcont_f : Continuous
      (fun w : PadicInt p => Multiplicative.toAdd (f (Multiplicative.ofAdd w))) :=
    hf
  have hcont_r : Continuous (fun w : PadicInt p => w * a) := continuous_id.mul continuous_const
  have ht := padicInt_tendsto_appr z
  have hl : Filter.Tendsto
      (fun n : ℕ => Multiplicative.toAdd (f (Multiplicative.ofAdd (z.appr n : PadicInt p))))
      Filter.atTop (nhds (Multiplicative.toAdd (f (Multiplicative.ofAdd z)))) :=
    (hcont_f.tendsto z).comp ht
  have hr : Filter.Tendsto (fun n : ℕ => (z.appr n : PadicInt p) * a)
      Filter.atTop (nhds (z * a)) :=
    (hcont_r.tendsto z).comp ht
  have hl' : Filter.Tendsto (fun n : ℕ => (z.appr n : PadicInt p) * a)
      Filter.atTop (nhds (Multiplicative.toAdd (f (Multiplicative.ofAdd z)))) := by
    simpa [Function.comp_def, hnat] using hl
  exact tendsto_nhds_unique hl' hr

/-- Every nonzero `p`-adic integer decomposes as `(p : ℤ_[p]) ^ e * u` with `e : ℕ` and unit `u`. -/
private lemma padicInt_eq_p_pow_mul_unit {p : ℕ} [Fact p.Prime] {a : PadicInt p} (ha : a ≠ 0) :
    ∃ (e : ℕ) (u : (PadicInt p)ˣ), a = (p : PadicInt p) ^ e * (u : PadicInt p) :=
  ⟨a.valuation, a.unitCoeff ha, by rw [mul_comm]; exact PadicInt.unitCoeff_spec ha⟩

/-- The ideals `(p : ℤ_[p]) ^ e₁` and `(p : ℤ_[p]) ^ e₂` have distinct divisibility sets when
`e₁ ≠ e₂`. -/
private lemma padicInt_p_pow_dvd_inj {p : ℕ} [hp : Fact p.Prime] {e₁ e₂ : ℕ}
    (h : ∀ x : PadicInt p, (p : PadicInt p) ^ e₁ ∣ x ↔ (p : PadicInt p) ^ e₂ ∣ x) :
    e₁ = e₂ := by
  have hp_norm : ‖(p : PadicInt p)‖ < 1 := by
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hnot : ∀ a b : ℕ, a < b → ¬ ((p : PadicInt p) ^ b ∣ (p : PadicInt p) ^ a) := by
    intro a b hab ⟨w, hw⟩
    have hn := congrArg norm hw
    rw [norm_pow, norm_mul, norm_pow] at hn
    have hpos : 0 < ‖(p : PadicInt p)‖ := by
      rw [PadicInt.norm_p]
      exact inv_pos.mpr (by exact_mod_cast hp.out.pos)
    have hlt1 : ‖(p : PadicInt p)‖ ^ b < ‖(p : PadicInt p)‖ ^ a :=
      pow_lt_pow_right_of_lt_one₀ hpos hp_norm hab
    have hle1 : ‖(p : PadicInt p)‖ ^ b * ‖w‖ ≤ ‖(p : PadicInt p)‖ ^ b :=
      mul_le_of_le_one_right (pow_nonneg hpos.le b) (PadicInt.norm_le_one w)
    linarith
  rcases lt_trichotomy e₁ e₂ with hlt | heq | hgt
  · exact False.elim (hnot e₁ e₂ hlt ((h ((p : PadicInt p) ^ e₁)).mp dvd_rfl))
  · exact heq
  · exact False.elim (hnot e₂ e₁ hgt ((h ((p : PadicInt p) ^ e₂)).mpr dvd_rfl))

/-- The open subgroup `zhatPrimaryComplementSet p e` as a `Subgroup (Multiplicative ZHat)`. -/
private def zhatPrimaryComplementSubgroup (p : ℕ) [hp : Fact p.Prime] (e : ℕ) :
    Subgroup (Multiplicative ZHat) where
  carrier := zhatPrimaryComplementSet p e
  one_mem' := dvd_zero ((p : PadicInt p) ^ e)
  mul_mem' ha hb := dvd_add ha hb
  inv_mem' ha := dvd_neg.mpr ha

/-- Multiplication by `p ^ e` on the `p`-th coordinate and the identity on all `q ≠ p` yields a
topological group isomorphism `Multiplicative ZHat ≃ₜ* zhatPrimaryComplementSubgroup p e`. -/
private noncomputable def zhatEquivPrimaryComplement (p : ℕ) [hp : Fact p.Prime] (e : ℕ) :
    Multiplicative ZHat ≃ₜ* ↥(zhatPrimaryComplementSubgroup p e) := by
  classical
  have hp0 : (p : PadicInt p) ^ e ≠ 0 :=
    pow_ne_zero e (by exact_mod_cast hp.out.ne_zero)
  let fwdFun : ZHat → ZHat := fun w q =>
    if h : q.1 = p then padicCast h.symm ((p : PadicInt p) ^ e * padicCast h (w q)) else w q
  have hfwd_p : ∀ w : ZHat, fwdFun w ⟨p, hp.out⟩ = (p : PadicInt p) ^ e * w ⟨p, hp.out⟩ := by
    intro w
    simp [fwdFun, padicCast_rfl]
  have hfwd_ne : ∀ (w : ZHat) (q : {q : ℕ // Nat.Prime q}), q.1 ≠ p → fwdFun w q = w q := by
    intro w q hq
    simp [fwdFun, hq]
  have hfwd_mem : ∀ g : Multiplicative ZHat,
      Multiplicative.ofAdd (fwdFun (Multiplicative.toAdd g)) ∈
        zhatPrimaryComplementSubgroup p e := by
    intro g
    change (p : PadicInt p) ^ e ∣ fwdFun (Multiplicative.toAdd g) ⟨p, hp.out⟩
    rw [hfwd_p]
    exact dvd_mul_right _ _
  let hom : Multiplicative ZHat →* ↥(zhatPrimaryComplementSubgroup p e) :=
    { toFun := fun g => ⟨Multiplicative.ofAdd (fwdFun (Multiplicative.toAdd g)), hfwd_mem g⟩
      map_one' := by
        apply Subtype.ext
        apply Multiplicative.toAdd.injective
        funext q
        by_cases hq : q.1 = p
        · have hqp : q = ⟨p, hp.out⟩ := Subtype.ext hq
          rw [hqp, toAdd_ofAdd, hfwd_p]
          exact mul_zero _
        · rw [toAdd_ofAdd, hfwd_ne _ q hq]
          rfl
      map_mul' := fun g₁ g₂ => by
        apply Subtype.ext
        apply Multiplicative.toAdd.injective
        funext q
        change fwdFun (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂) q =
          fwdFun (Multiplicative.toAdd g₁) q + fwdFun (Multiplicative.toAdd g₂) q
        by_cases hq : q.1 = p
        · have hqp : q = ⟨p, hp.out⟩ := Subtype.ext hq
          rw [hqp, hfwd_p, hfwd_p, hfwd_p]
          exact mul_add _ _ _
        · rw [hfwd_ne _ q hq, hfwd_ne _ q hq, hfwd_ne _ q hq]
          rfl }
  have hbij : Function.Bijective hom := by
    refine ⟨fun g₁ g₂ heq => ?_, fun ⟨y, hy⟩ => ?_⟩
    · have h1 := congrArg (fun s : ↥(zhatPrimaryComplementSubgroup p e) =>
        Multiplicative.toAdd s.1) heq
      apply Multiplicative.toAdd.injective
      funext q
      have hq1 := congrFun h1 q
      by_cases hq : q.1 = p
      · have hqp : q = ⟨p, hp.out⟩ := Subtype.ext hq
        rw [hqp] at hq1 ⊢
        change fwdFun (Multiplicative.toAdd g₁) ⟨p, hp.out⟩ =
          fwdFun (Multiplicative.toAdd g₂) ⟨p, hp.out⟩ at hq1
        rw [hfwd_p, hfwd_p] at hq1
        exact mul_left_cancel₀ hp0 hq1
      · change fwdFun (Multiplicative.toAdd g₁) q = fwdFun (Multiplicative.toAdd g₂) q at hq1
        rwa [hfwd_ne _ q hq, hfwd_ne _ q hq] at hq1
    · rcases hy with ⟨u, hu⟩
      let w : ZHat := fun q =>
        if h : q.1 = p then padicCast h.symm u else Multiplicative.toAdd y q
      refine ⟨Multiplicative.ofAdd w, ?_⟩
      apply Subtype.ext
      apply Multiplicative.toAdd.injective
      funext q
      change fwdFun w q = Multiplicative.toAdd y q
      by_cases hq : q.1 = p
      · have hqp : q = ⟨p, hp.out⟩ := Subtype.ext hq
        rw [hqp, hfwd_p]
        have hwp : w ⟨p, hp.out⟩ = u := by simp [w, padicCast_rfl]
        rw [hwp, ← hu]
      · rw [hfwd_ne _ q hq]
        exact dif_neg hq
  have hcont : Continuous hom := by
    refine Continuous.subtype_mk
      (continuous_ofAdd.comp (continuous_pi fun q : {q : ℕ // Nat.Prime q} => ?_)) _
    by_cases hq : q.1 = p
    · have hqp : q = ⟨p, hp.out⟩ := Subtype.ext hq
      subst hqp
      have hm : Continuous (fun z : PadicInt p => (p : PadicInt p) ^ e * z) :=
        continuous_const_mul ((p : PadicInt p) ^ e)
      have hc : Continuous (fun g : Multiplicative ZHat =>
          (p : PadicInt p) ^ e * Multiplicative.toAdd g ⟨p, hp.out⟩) :=
        hm.comp (continuous_mult_coord (f := Subtype.val) ⟨p, hp.out⟩)
      exact hc.congr fun g => (hfwd_p (Multiplicative.toAdd g)).symm
    · exact (continuous_mult_coord (f := Subtype.val) q).congr
        fun g => (hfwd_ne (Multiplicative.toAdd g) q hq).symm
  have : CompactSpace (Multiplicative ZHat) := inferInstanceAs (CompactSpace ZHat)
  have : T2Space (Multiplicative ZHat) := inferInstanceAs (T2Space ZHat)
  have : T2Space ↥(zhatPrimaryComplementSubgroup p e) := inferInstance
  exact continuousMulEquivOfBijective hom hbij hcont

/-- Projection onto coordinates `q ≠ p` restricts to a continuous surjective homomorphism
`zhatPrimaryComplementSubgroup p e →* Multiplicative (PrimeComplement p)` with kernel
`zhatPrimarySet p e`. -/
private def zhatPrimaryComplementProj (p : ℕ) [Fact p.Prime] (e : ℕ) :
    ↥(zhatPrimaryComplementSubgroup p e) →* Multiplicative (PrimeComplement p) where
  toFun g := Multiplicative.ofAdd fun q => Multiplicative.toAdd g.1 ⟨q.1, q.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma zhatPrimaryComplementProj_continuous (p : ℕ) [Fact p.Prime] (e : ℕ) :
    Continuous (zhatPrimaryComplementProj p e) :=
  continuous_ofAdd.comp (continuous_pi fun q =>
    (continuous_mult_coord (f := Subtype.val) ⟨q.1, q.2.1⟩).comp continuous_subtype_val)

private lemma zhatPrimaryComplementProj_surjective (p : ℕ) [Fact p.Prime] (e : ℕ) :
    Function.Surjective (zhatPrimaryComplementProj p e) := by
  classical
  intro y
  let w : ZHat := fun q =>
    if hq : q.1 ≠ p then Multiplicative.toAdd y ⟨q.1, q.2, hq⟩ else 0
  have hw : Multiplicative.ofAdd w ∈ zhatPrimaryComplementSubgroup p e := by
    change (p : PadicInt p) ^ e ∣ w ⟨p, Fact.out⟩
    simp [w]
  refine ⟨⟨Multiplicative.ofAdd w, hw⟩, ?_⟩
  apply Multiplicative.toAdd.injective
  funext q
  simp [zhatPrimaryComplementProj, w, q.2.2]

private lemma zhatPrimaryComplementProj_ker (p : ℕ) [Fact p.Prime] (e : ℕ)
    (g : ↥(zhatPrimaryComplementSubgroup p e)) :
    zhatPrimaryComplementProj p e g = 1 ↔ g.1 ∈ zhatPrimarySet p e := by
  constructor
  · intro h
    refine ⟨g.2, fun q hq => ?_⟩
    exact congrFun (congrArg Multiplicative.toAdd h) ⟨q.1, q.2, hq⟩
  · rintro ⟨_, hne⟩
    apply Multiplicative.toAdd.injective
    funext q
    exact hne ⟨q.1, q.2.1⟩ q.2.2

/-- Every closed subgroup of `Multiplicative ZHat` topologically isomorphic to
`Multiplicative ℤ_[p]` equals `zhatPrimarySet p e` for a unique `e : ℕ`, and lies inside the
clopen `ZHat`-isomorphic subgroup `zhatPrimaryComplementSet p e` whose projection to
`Multiplicative (PrimeComplement p)` is continuous, surjective, and has kernel `U`. -/
theorem zhat_closed_zp_subgroup_classification (p : ℕ) [hp : Fact p.Prime]
    (U : Subgroup (Multiplicative ZHat))
    (hiso : Nonempty (↥U ≃ₜ* Multiplicative (PadicInt p))) :
    (∃! e : ℕ, (U : Set (Multiplicative ZHat)) = zhatPrimarySet p e) ∧
    ∃ (e : ℕ) (V : Subgroup (Multiplicative ZHat)),
      (V : Set (Multiplicative ZHat)) = zhatPrimaryComplementSet p e ∧
      IsClosed (V : Set (Multiplicative ZHat)) ∧
      U ≤ V ∧
      Nonempty (↥V ≃ₜ* Multiplicative ZHat) ∧
      ∃ π : ↥V →* Multiplicative (PrimeComplement p),
        Continuous π ∧ Function.Surjective π ∧ ∀ v : ↥V, π v = 1 ↔ v.1 ∈ U := by
  rcases hiso with ⟨φ⟩
  let ψ : Multiplicative (PadicInt p) ≃ₜ* ↥U := φ.symm
  let ι : Multiplicative (PadicInt p) →* Multiplicative ZHat := U.subtype.comp ψ.toMonoidHom
  have hι_cont : Continuous ι := continuous_subtype_val.comp ψ.continuous
  have hcoord_ne : ∀ (q : {q : ℕ // Nat.Prime q}), q.1 ≠ p →
      ∀ x : Multiplicative (PadicInt p), Multiplicative.toAdd (ι x) q = 0 := by
    intro q hq x
    let πq : Multiplicative ZHat →* Multiplicative (PadicInt q.1) :=
      { toFun := fun g => Multiplicative.ofAdd (Multiplicative.toAdd g q)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hπq_cont : Continuous πq :=
      continuous_ofAdd.comp (continuous_mult_coord (f := Subtype.val) q)
    have h1 := continuous_mulHom_padicInt_eq_one_of_ne hq (πq.comp ι) (hπq_cont.comp hι_cont) x
    exact congrArg Multiplicative.toAdd h1
  let πp : Multiplicative ZHat →* Multiplicative (PadicInt p) :=
    { toFun := fun g => Multiplicative.ofAdd (Multiplicative.toAdd g ⟨p, hp.out⟩)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hπp_cont : Continuous πp :=
    continuous_ofAdd.comp (continuous_mult_coord (f := Subtype.val) ⟨p, hp.out⟩)
  have hcoord_p : ∀ z : PadicInt p,
      Multiplicative.toAdd (ι (Multiplicative.ofAdd z)) ⟨p, hp.out⟩ =
        z * Multiplicative.toAdd (ι (Multiplicative.ofAdd 1)) ⟨p, hp.out⟩ :=
    continuous_mulHom_padicInt_self (πp.comp ι) (hπp_cont.comp hι_cont)
  set a : PadicInt p := Multiplicative.toAdd (ι (Multiplicative.ofAdd 1)) ⟨p, hp.out⟩
  have ha_ne : a ≠ 0 := by
    intro ha0
    have h1 : ι (Multiplicative.ofAdd 1) = 1 := by
      apply Multiplicative.toAdd.injective
      funext q
      by_cases hq : q.1 = p
      · have hqp : q = ⟨p, hp.out⟩ := Subtype.ext hq
        rw [hqp]
        exact ha0
      · exact hcoord_ne q hq (Multiplicative.ofAdd 1)
    have hψ : ψ (Multiplicative.ofAdd 1) = 1 := Subtype.ext h1
    have h01 : Multiplicative.ofAdd (1 : PadicInt p) = 1 := ψ.injective (hψ.trans (map_one ψ).symm)
    exact one_ne_zero (congrArg Multiplicative.toAdd h01)
  rcases padicInt_eq_p_pow_mul_unit ha_ne with ⟨e, u, ha_eq⟩
  have hU_eq : (U : Set (Multiplicative ZHat)) = zhatPrimarySet p e := by
    ext g
    constructor
    · intro hg
      let z : PadicInt p := Multiplicative.toAdd (φ ⟨g, hg⟩)
      have hgz : ι (Multiplicative.ofAdd z) = g := by
        change (ψ (φ ⟨g, hg⟩)).1 = g
        simp [ψ]
      rw [← hgz]
      refine ⟨?_, fun q hq => hcoord_ne q hq (Multiplicative.ofAdd z)⟩
      rw [hcoord_p z, ha_eq]
      exact ⟨z * (u : PadicInt p), by ring⟩
    · rintro ⟨⟨w, hw⟩, hne⟩
      let z : PadicInt p := w * (↑u⁻¹ : PadicInt p)
      have hgz : ι (Multiplicative.ofAdd z) = g := by
        apply Multiplicative.toAdd.injective
        funext q
        by_cases hq : q.1 = p
        · have hqp : q = ⟨p, hp.out⟩ := Subtype.ext hq
          rw [hqp, hcoord_p z, ha_eq, hw]
          simp only [z]
          calc w * (↑u⁻¹ : PadicInt p) * ((p : PadicInt p) ^ e * (u : PadicInt p))
              = (p : PadicInt p) ^ e * w * ((↑u⁻¹ : PadicInt p) * (u : PadicInt p)) := by ring
            _ = (p : PadicInt p) ^ e * w * 1 := by rw [Units.inv_mul]
            _ = (p : PadicInt p) ^ e * w := mul_one _
        · rw [hcoord_ne q hq (Multiplicative.ofAdd z), hne q hq]
      rw [← hgz]
      exact (ψ (Multiplicative.ofAdd z)).2
  have huniq : ∀ e' : ℕ, (U : Set (Multiplicative ZHat)) = zhatPrimarySet p e' → e' = e := by
    intro e' he'
    classical
    have hset : zhatPrimarySet p e' = zhatPrimarySet p e := he'.symm.trans hU_eq
    refine padicInt_p_pow_dvd_inj (p := p) fun x => ?_
    let gx : Multiplicative ZHat := Multiplicative.ofAdd fun q =>
      if h : q.1 = p then padicCast h.symm x else 0
    have hgx : ∀ k : ℕ, gx ∈ zhatPrimarySet p k ↔ (p : PadicInt p) ^ k ∣ x := by
      intro k
      refine ⟨fun hk => ?_, fun hk => ⟨?_, fun q hq => dif_neg hq⟩⟩
      · have h1 := hk.1
        change (p : PadicInt p) ^ k ∣
          (if h : p = p then padicCast h.symm x else 0) at h1
        rwa [dif_pos rfl] at h1
      · change (p : PadicInt p) ^ k ∣ (if h : p = p then padicCast h.symm x else 0)
        rwa [dif_pos rfl]
    rw [← hgx e', ← hgx e, hset]
  have hV_closed : IsClosed (zhatPrimaryComplementSet p e) := by
    have h_eq : zhatPrimaryComplementSet p e =
        (fun g : Multiplicative ZHat => Multiplicative.toAdd g ⟨p, hp.out⟩) ⁻¹'
          ((PadicInt.toZModPow (p := p) e) ⁻¹' {0}) := by
      ext g
      change ((p : PadicInt p) ^ e ∣ Multiplicative.toAdd g ⟨p, hp.out⟩) ↔
        PadicInt.toZModPow e (Multiplicative.toAdd g ⟨p, hp.out⟩) = 0
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    rw [h_eq]
    exact (isClosed_padicInt_toZModPow_fiber p e 0).preimage
      (continuous_mult_coord (f := Subtype.val) ⟨p, hp.out⟩)
  refine ⟨⟨e, hU_eq, huniq⟩, e, zhatPrimaryComplementSubgroup p e, rfl, hV_closed, ?_,
    ⟨(zhatEquivPrimaryComplement p e).symm⟩, zhatPrimaryComplementProj p e,
    zhatPrimaryComplementProj_continuous p e, zhatPrimaryComplementProj_surjective p e,
    fun v => ?_⟩
  · intro g hg
    have hg' : g ∈ zhatPrimarySet p e := hU_eq ▸ hg
    exact hg'.1
  · rw [zhatPrimaryComplementProj_ker]
    change v.1 ∈ zhatPrimarySet p e ↔ v.1 ∈ (U : Set (Multiplicative ZHat))
    rw [hU_eq]

/-- Prime-divisibility obstruction: whenever a prime `q` lies in `S₂ \ S₁`, the abstract groups
`Multiplicative (ProcyclicProduct S₁)` and `Multiplicative (ProcyclicProduct S₂)` are not
isomorphic (even without any continuity assumption). -/
theorem not_nonempty_procyclicProduct_mulEquiv {S₁ S₂ : Set ℕ} {q : ℕ} (hq : q.Prime)
    (hq₁ : q ∉ S₁) (hq₂ : q ∈ S₂) :
    IsEmpty (Multiplicative (ProcyclicProduct S₁) ≃* Multiplicative (ProcyclicProduct S₂)) := by
  refine ⟨fun φ => ?_⟩
  have hdiv₁ : ∀ x : Multiplicative (ProcyclicProduct S₁),
      ∃ y : Multiplicative (ProcyclicProduct S₁), y ^ q = x := by
    intro x
    have hunit : ∀ r : {r : ℕ // Nat.Prime r ∧ r ∈ S₁}, IsUnit (q : PadicInt r.1) := by
      intro r
      refine padicInt_isUnit_natCast_of_not_dvd fun hd => ?_
      have heq : r.1 = q := (Nat.prime_dvd_prime_iff_eq r.2.1 hq).mp hd
      exact hq₁ (heq ▸ r.2.2)
    refine ⟨Multiplicative.ofAdd fun r =>
      ↑((hunit r).unit⁻¹) * Multiplicative.toAdd x r, ?_⟩
    apply Multiplicative.toAdd.injective
    funext r
    change (q : PadicInt r.1) * (↑((hunit r).unit⁻¹) * Multiplicative.toAdd x r) =
      Multiplicative.toAdd x r
    rw [← mul_assoc]
    have hmul : (q : PadicInt r.1) * ↑((hunit r).unit⁻¹) = 1 :=
      IsUnit.mul_val_inv (hunit r)
    rw [hmul, one_mul]
  let g₁ : Multiplicative (ProcyclicProduct S₂) := Multiplicative.ofAdd fun _ => 1
  rcases hdiv₁ (φ.symm g₁) with ⟨y, hy⟩
  have hz : (φ y) ^ q = g₁ := by
    rw [← map_pow, hy, MulEquiv.apply_symm_apply]
  have : Fact q.Prime := ⟨hq⟩
  let qIdx : {r : ℕ // Nat.Prime r ∧ r ∈ S₂} := ⟨q, hq, hq₂⟩
  have hcoord : (q : PadicInt q) * Multiplicative.toAdd (φ y) qIdx = 1 := by
    have h1 := congrFun (congrArg Multiplicative.toAdd hz) qIdx
    simpa [g₁, toAdd_pow, nsmul_eq_mul] using h1
  have hn : ‖(q : PadicInt q) * Multiplicative.toAdd (φ y) qIdx‖ = ‖(1 : PadicInt q)‖ :=
    congrArg norm hcoord
  rw [norm_mul, PadicInt.norm_p, norm_one] at hn
  have hle : ‖Multiplicative.toAdd (φ y) qIdx‖ ≤ 1 := PadicInt.norm_le_one _
  have hqinv : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)
  have hnn : 0 ≤ ‖Multiplicative.toAdd (φ y) qIdx‖ := norm_nonneg _
  have hprod : (q : ℝ)⁻¹ * ‖Multiplicative.toAdd (φ y) qIdx‖ < 1 := by
    calc (q : ℝ)⁻¹ * ‖Multiplicative.toAdd (φ y) qIdx‖
        ≤ (q : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (by positivity))
      _ = (q : ℝ)⁻¹ := mul_one _
      _ < 1 := hqinv
  linarith

/-- For every prime `p`, the multiplicative groups of `ℤ_[p]` and `ZHat` are not isomorphic even
as abstract groups. -/
theorem not_nonempty_zp_mulEquiv_zhat (p : ℕ) [hp : Fact p.Prime] :
    IsEmpty (Multiplicative (PadicInt p) ≃* Multiplicative ZHat) := by
  rcases Nat.exists_infinite_primes (p + 1) with ⟨q, hqp, hq⟩
  have hne : q ≠ p := by omega
  have he₁ : Multiplicative (PadicInt p) ≃* Multiplicative (ProcyclicProduct ({p} : Set ℕ)) :=
    { toFun := fun x => Multiplicative.ofAdd fun r =>
        padicCast (Set.mem_singleton_iff.mp r.2.2).symm (Multiplicative.toAdd x)
      invFun := fun y => Multiplicative.ofAdd (Multiplicative.toAdd y ⟨p, hp.out, rfl⟩)
      left_inv := fun _ => rfl
      right_inv := fun y => by
        apply Multiplicative.toAdd.injective
        funext ⟨r, _, hrp⟩
        cases hrp
        rfl
      map_mul' := fun _ _ => by
        apply Multiplicative.toAdd.injective
        funext ⟨r, _, hrp⟩
        cases hrp
        rfl }
  have he₂ : Multiplicative ZHat ≃* Multiplicative (ProcyclicProduct {r : ℕ | r.Prime}) :=
    { toFun := fun x => Multiplicative.ofAdd fun r => Multiplicative.toAdd x ⟨r.1, r.2.1⟩
      invFun := fun y => Multiplicative.ofAdd fun r => Multiplicative.toAdd y ⟨r.1, r.2, r.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  have hempty := not_nonempty_procyclicProduct_mulEquiv (S₁ := ({p} : Set ℕ))
    (S₂ := {r : ℕ | r.Prime}) hq (by simpa using hne) hq
  exact ⟨fun φ => hempty.false ((he₁.symm.trans φ).trans he₂)⟩

/-- In any finite group `Q` and for any prime `q` and `g : Q`, there exists a unique element
`y ∈ Subgroup.zpowers g` whose order is a power of `q` such that `orderOf (y * g⁻¹)` is coprime
to `q`. -/
private lemma finite_group_unique_qPrimary_part {Q : Type*} [Group Q] [Finite Q]
    (q : ℕ) (hq : q.Prime) (g : Q) :
    ∃! y : Q, y ∈ Subgroup.zpowers g ∧
      (∃ a : ℕ, orderOf y = q ^ a) ∧ Nat.Coprime (orderOf (y * g⁻¹)) q := by
  have hpos : 0 < orderOf g := orderOf_pos g
  set a : ℕ := (orderOf g).factorization q
  set m : ℕ := orderOf g / q ^ a
  have hdvd : q ^ a ∣ orderOf g := Nat.ordProj_dvd (orderOf g) q
  have hord : orderOf g = q ^ a * m := (Nat.mul_div_cancel' hdvd).symm
  have hcop_qm : Nat.Coprime q m :=
    (hq.coprime_iff_not_dvd).mpr (Nat.not_dvd_ordCompl hq hpos.ne')
  have hcop : Nat.Coprime m (q ^ a) := hcop_qm.symm.pow_right a
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 => by
    rw [hm0, mul_zero] at hord
    exact hpos.ne' hord
  have hbez : ∃ k : ℕ, q ^ a ∣ k * m - 1 ∧ 1 ≤ k * m := by
    by_cases ha0 : a = 0
    · exact ⟨1, by simp [ha0], by omega⟩
    · have hqa1 : 1 < q ^ a := one_lt_pow₀ hq.one_lt ha0
      have : NeZero (q ^ a) := ⟨by omega⟩
      let inv_m : ZMod (q ^ a) := ((ZMod.unitOfCoprime m hcop)⁻¹ : (ZMod (q ^ a))ˣ)
      have hmul : (inv_m.val * m : ℕ) ≡ 1 [MOD q ^ a] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        rw [ZMod.natCast_zmod_val]
        exact Units.inv_mul (ZMod.unitOfCoprime m hcop)
      have hkm_pos : 1 ≤ inv_m.val * m := by
        by_contra h0
        have hzero : inv_m.val * m = 0 := by omega
        rw [hzero] at hmul
        have h1 : q ^ a ∣ 1 := Nat.modEq_zero_iff_dvd.mp hmul.symm
        exact absurd (Nat.le_of_dvd one_pos h1) (by omega)
      exact ⟨inv_m.val, (Nat.modEq_iff_dvd' hkm_pos).mp hmul.symm, hkm_pos⟩
  rcases hbez with ⟨k, hkdvd, hkm1⟩
  let y : Q := g ^ (k * m)
  have hy_mem : y ∈ Subgroup.zpowers g := ⟨((k * m : ℕ) : ℤ), zpow_natCast g (k * m)⟩
  have hy_pow : y ^ (q ^ a) = 1 := by
    simp only [y, ← pow_mul]
    rw [show k * m * q ^ a = (q ^ a * m) * k by ring, ← hord, pow_mul, pow_orderOf_eq_one,
      one_pow]
  have hy_ord : ∃ b : ℕ, orderOf y = q ^ b := by
    have hd : orderOf y ∣ q ^ a := orderOf_dvd_of_pow_eq_one hy_pow
    rcases (Nat.dvd_prime_pow hq).mp hd with ⟨b, _, hb⟩
    exact ⟨b, hb⟩
  have hy_diff : (y * g⁻¹) ^ m = 1 := by
    have h1 : y * g⁻¹ = g ^ (k * m - 1) := by
      apply mul_right_cancel (b := g)
      rw [inv_mul_cancel_right, ← pow_succ, show k * m - 1 + 1 = k * m by omega]
    rw [h1, ← pow_mul]
    rcases hkdvd with ⟨t, ht⟩
    rw [ht, show q ^ a * t * m = (q ^ a * m) * t by ring, ← hord, pow_mul, pow_orderOf_eq_one,
      one_pow]
  have hy_cop : Nat.Coprime (orderOf (y * g⁻¹)) q :=
    Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hy_diff) hcop_qm.symm
  refine ⟨y, ⟨hy_mem, hy_ord, hy_cop⟩, ?_⟩
  rintro z ⟨⟨rz, hrz⟩, ⟨bz, hbz⟩, hcz⟩
  dsimp only at hrz
  have hcomm : Commute (z * g⁻¹) (y * g⁻¹)⁻¹ := by
    have hc1 : ∀ s t : ℤ, Commute (g ^ s) (g ^ t) := fun s t => by
      rw [commute_iff_eq, ← zpow_add, ← zpow_add, add_comm]
    have hz1 : z * g⁻¹ = g ^ (rz - 1) := by
      rw [← hrz, zpow_sub_one]
    have hy1 : (y * g⁻¹)⁻¹ = g ^ (1 - ((k * m : ℕ) : ℤ)) := by
      have h0 : y * g⁻¹ = g ^ (((k * m : ℕ) : ℤ) - 1) := by
        rw [zpow_sub_one, zpow_natCast]
      rw [h0, ← zpow_neg, neg_sub]
    rw [hz1, hy1]
    exact hc1 _ _
  have hcomm_zy : Commute z y⁻¹ := by
    have hyinv : y⁻¹ = g ^ (-((k * m : ℕ) : ℤ)) := by rw [zpow_neg, zpow_natCast]
    rw [← hrz, hyinv, commute_iff_eq, ← zpow_add, ← zpow_add, add_comm]
  have heq_prod : z * y⁻¹ = (z * g⁻¹) * (y * g⁻¹)⁻¹ := by group
  have hd1 : orderOf (z * y⁻¹) ∣ q ^ (bz + a) := by
    refine orderOf_dvd_of_pow_eq_one ?_
    have hzpow : z ^ (q ^ (bz + a)) = 1 := by
      rw [pow_add, pow_mul, ← hbz, pow_orderOf_eq_one, one_pow]
    have hypow : (y⁻¹) ^ (q ^ (bz + a)) = 1 := by
      rw [inv_pow, pow_add, mul_comm (q ^ bz), pow_mul, hy_pow, one_pow, inv_one]
    rw [hcomm_zy.mul_pow, hzpow, hypow, one_mul]
  have hd2 : orderOf (z * y⁻¹) ∣ orderOf (z * g⁻¹) * orderOf (y * g⁻¹) := by
    rw [heq_prod]
    refine orderOf_dvd_of_pow_eq_one ?_
    rw [hcomm.mul_pow, pow_mul, pow_orderOf_eq_one, one_pow, one_mul, inv_pow,
      mul_comm (orderOf (z * g⁻¹)), pow_mul, pow_orderOf_eq_one, one_pow, inv_one]
  have hcop_all : Nat.Coprime (q ^ (bz + a)) (orderOf (z * g⁻¹) * orderOf (y * g⁻¹)) :=
    (hcz.symm.mul_right hy_cop.symm).pow_left (bz + a)
  have hd_one : orderOf (z * y⁻¹) ∣ 1 :=
    hcop_all.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2
  have hord1 : orderOf (z * y⁻¹) = 1 := Nat.dvd_one.mp hd_one
  exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp hord1)

/-- In a compact Hausdorff topological group `G` whose identity neighborhoods contain open normal
subgroups (automatically of finite index by compactness), every compatible family in the finite
quotients `G ⧸ N` comes from a unique element of `G`. -/
private lemma profinite_unique_lift_of_compatible {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (hbasis : ∀ U ∈ nhds (1 : G),
      ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ (N : Set G) ⊆ U)
    (sys : ∀ (N : Subgroup G) [N.Normal], IsOpen (N : Set G) → G ⧸ N)
    (hcompat : ∀ (N₁ N₂ : Subgroup G) [N₁.Normal] (hO₁ : IsOpen (N₁ : Set G))
      [N₂.Normal] (hO₂ : IsOpen (N₂ : Set G)) (hle : N₁ ≤ N₂),
      QuotientGroup.map N₁ N₂ (MonoidHom.id G) (Subgroup.comap_id N₂ ▸ hle) (sys N₁ hO₁) =
        sys N₂ hO₂) :
    ∃! g : G, ∀ (N : Subgroup G) [N.Normal] (hO : IsOpen (N : Set G)),
      QuotientGroup.mk' N g = sys N hO := by
  let idx := {N : Subgroup G // N.Normal ∧ IsOpen (N : Set G)}
  let C : idx → Set G := fun i =>
    have : i.1.Normal := i.2.1
    (QuotientGroup.mk' i.1) ⁻¹' {sys i.1 i.2.2}
  have hC_closed : ∀ i : idx, IsClosed (C i) := by
    intro i
    have : i.1.Normal := i.2.1
    rcases QuotientGroup.mk'_surjective i.1 (sys i.1 i.2.2) with ⟨x, hx⟩
    have heq : C i = (fun g : G => x⁻¹ * g) ⁻¹' (i.1 : Set G) := by
      ext g
      change QuotientGroup.mk' i.1 g = sys i.1 i.2.2 ↔ x⁻¹ * g ∈ i.1
      rw [← hx, eq_comm, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    rw [heq]
    exact (i.1.isClosed_of_isOpen i.2.2).preimage (continuous_const.mul continuous_id)
  have hC_fip : ∀ s : Finset idx, (⋂ i ∈ s, C i).Nonempty := by
    intro s
    classical
    let M : Subgroup G := ⨅ i ∈ s, i.1
    have hM_norm : M.Normal := by
      refine ⟨fun n hn g => ?_⟩
      simp only [M, Subgroup.mem_iInf] at hn ⊢
      exact fun i hi => (i.2.1).conj_mem n (hn i hi) g
    have : M.Normal := hM_norm
    have hM_open : IsOpen (M : Set G) := by
      have hset : (M : Set G) = ⋂ i ∈ (s : Set idx), (i.1 : Set G) := by
        ext x
        simp [M]
      rw [hset]
      exact s.finite_toSet.isOpen_biInter fun i _ => i.2.2
    rcases QuotientGroup.mk'_surjective M (sys M hM_open) with ⟨g, hg⟩
    refine ⟨g, Set.mem_iInter₂.mpr fun i hi => ?_⟩
    have : i.1.Normal := i.2.1
    change QuotientGroup.mk' i.1 g = sys i.1 i.2.2
    have hle : M ≤ i.1 := biInf_le (fun j : idx => j.1) hi
    rw [← hcompat M i.1 hM_open i.2.2 hle, ← hg]
    rfl
  have hne : (⋂ i : idx, C i).Nonempty :=
    CompactSpace.iInter_nonempty hC_closed hC_fip
  rcases hne with ⟨g, hg⟩
  have hg_spec : ∀ (N : Subgroup G) [hN : N.Normal] (hO : IsOpen (N : Set G)),
      QuotientGroup.mk' N g = sys N hO :=
    fun N hN hO => Set.mem_iInter.mp hg ⟨N, hN, hO⟩
  refine ⟨g, hg_spec, fun g' hg' => ?_⟩
  by_contra hne_g
  have h1ne : g' * g⁻¹ ≠ 1 := fun h => hne_g (mul_inv_eq_one.mp h)
  rcases t2_separation h1ne.symm with ⟨U, V, hUo, _, h1U, hgV, hdisj⟩
  rcases hbasis U (hUo.mem_nhds h1U) with ⟨N, hN, hO, hNU⟩
  have : N.Normal := hN
  have hmk : QuotientGroup.mk' N g' = QuotientGroup.mk' N g :=
    (hg' N hO).trans (hg_spec N hO).symm
  have hmemN : g' * g⁻¹ ∈ N := by
    have h1 : QuotientGroup.mk' N (g' * g⁻¹) = 1 := by
      rw [map_mul, map_inv, hmk, mul_inv_cancel]
    exact (QuotientGroup.eq_one_iff (g' * g⁻¹)).mp h1
  exact Set.disjoint_left.mp hdisj (hNU hmemN) hgV

/-- Every open subgroup of a compact topological group gives a finite quotient type. -/
private lemma finite_quotient_of_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (N : Subgroup G) (hO : IsOpen (N : Set G)) :
    Finite (G ⧸ N) := by
  have hcov : (Set.univ : Set G) ⊆ ⋃ q : G ⧸ N, (QuotientGroup.mk (s := N)) ⁻¹' {q} := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨QuotientGroup.mk x, rfl⟩
  have hop : ∀ q : G ⧸ N, IsOpen ((QuotientGroup.mk (s := N)) ⁻¹' {q}) := by
    intro q
    rcases QuotientGroup.mk_surjective q with ⟨x, rfl⟩
    have heq : (QuotientGroup.mk (s := N)) ⁻¹' {QuotientGroup.mk x} =
        (fun g : G => x⁻¹ * g) ⁻¹' (N : Set G) := by
      ext g
      change QuotientGroup.mk (s := N) g = QuotientGroup.mk (s := N) x ↔ x⁻¹ * g ∈ N
      rw [eq_comm, QuotientGroup.eq]
    rw [heq]
    exact hO.preimage (continuous_const.mul continuous_id)
  rcases isCompact_univ.elim_finite_subcover _ hop hcov with ⟨s, hs⟩
  have hmem : ∀ q : G ⧸ N, q ∈ s := by
    intro q
    rcases QuotientGroup.mk_surjective q with ⟨x, rfl⟩
    rcases Set.mem_iUnion₂.mp (hs (Set.mem_univ x)) with ⟨q', hq', hxq'⟩
    have heq : QuotientGroup.mk (s := N) x = q' := hxq'
    rwa [heq]
  exact Set.finite_univ_iff.mp (s.finite_toSet.subset fun q _ => hmem q)

/-- Continuous `q`-primary section `Multiplicative ℤ_[q] →* G` lifting a single coordinate `q ≠ p`
of a profinite central extension `1 → ℤ_[p] → G → PrimeComplement p → 1`. -/
private lemma profinite_qPrimary_section {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (hbasis : ∀ U ∈ nhds (1 : G), ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ (N : Set G) ⊆ U)
    {p : ℕ} (π : G →* Multiplicative (PrimeComplement p)) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π)
    (q : {q : ℕ // Nat.Prime q ∧ q ≠ p}) :
    ∃ s : Multiplicative (PadicInt q.1) →* G,
      Continuous s ∧
      (∀ (z : PadicInt q.1) (N : Subgroup G) [N.Normal], IsOpen (N : Set G) →
        ∃ b : ℕ, orderOf (QuotientGroup.mk' N (s (Multiplicative.ofAdd z))) = q.1 ^ b) ∧
      (∀ z : PadicInt q.1, ∀ r : {r : ℕ // Nat.Prime r ∧ r ≠ p},
        Multiplicative.toAdd (π (s (Multiplicative.ofAdd z))) r =
          if h : r = q then padicCast (congrArg Subtype.val h).symm z else 0) := by
  classical
  let e_q : PrimeComplement p := fun r => if r = q then 1 else 0
  rcases hπ_surj (Multiplicative.ofAdd e_q) with ⟨gq, hgq⟩
  have hfin : ∀ (N : Subgroup G), IsOpen (N : Set G) → Finite (G ⧸ N) :=
    finite_quotient_of_isOpen
  let yQuot : ∀ (N : Subgroup G) [N.Normal] (hO : IsOpen (N : Set G)),
      {y : G ⧸ N // y ∈ Subgroup.zpowers (QuotientGroup.mk' N gq) ∧
        (∃ a : ℕ, orderOf y = q.1 ^ a) ∧
        Nat.Coprime (orderOf (y * (QuotientGroup.mk' N gq)⁻¹)) q.1} :=
    fun N _ hO =>
      let _ : Finite (G ⧸ N) := hfin N hO
      Nonempty.some ⟨let ex := (finite_group_unique_qPrimary_part q.1 q.2.1
        (QuotientGroup.mk' N gq)).exists;
        Nonempty.some (nonempty_subtype.mpr ex)⟩
  have hy_compat : ∀ (N₁ N₂ : Subgroup G) [N₁.Normal] (hO₁ : IsOpen (N₁ : Set G))
      [N₂.Normal] (hO₂ : IsOpen (N₂ : Set G)) (hle : N₁ ≤ N₂),
      QuotientGroup.map N₁ N₂ (MonoidHom.id G) (Subgroup.comap_id N₂ ▸ hle)
        (yQuot N₁ hO₁).1 = (yQuot N₂ hO₂).1 := by
    intro N₁ N₂ hN₁ hO₁ hN₂ hO₂ hle
    let _ : Finite (G ⧸ N₂) := hfin N₂ hO₂
    let f := QuotientGroup.map N₁ N₂ (MonoidHom.id G) (Subgroup.comap_id N₂ ▸ hle)
    rcases (yQuot N₁ hO₁) with ⟨y₁, ⟨k, hk⟩, ⟨a₁, ha₁⟩, hcop₁⟩
    refine (finite_group_unique_qPrimary_part q.1 q.2.1 (QuotientGroup.mk' N₂ gq)).unique ?_
      (yQuot N₂ hO₂).2
    refine ⟨⟨k, ?_⟩, ?_, ?_⟩
    · dsimp only at hk
      change f (QuotientGroup.mk' N₁ gq) ^ k = f y₁
      rw [← map_zpow, hk]
    · have hd : orderOf (f y₁) ∣ q.1 ^ a₁ := ha₁ ▸ orderOf_map_dvd f y₁
      rcases (Nat.dvd_prime_pow q.2.1).mp hd with ⟨b, _, hb⟩
      exact ⟨b, hb⟩
    · have hf_diff : f (y₁ * (QuotientGroup.mk' N₁ gq)⁻¹) =
          f y₁ * (QuotientGroup.mk' N₂ gq)⁻¹ := by
        rw [map_mul, map_inv]
        rfl
      have hd : orderOf (f y₁ * (QuotientGroup.mk' N₂ gq)⁻¹) ∣
          orderOf (y₁ * (QuotientGroup.mk' N₁ gq)⁻¹) :=
        hf_diff ▸ orderOf_map_dvd f _
      exact Nat.Coprime.coprime_dvd_left hd hcop₁
  let sQuot : PadicInt q.1 → ∀ (N : Subgroup G) [N.Normal], IsOpen (N : Set G) → G ⧸ N :=
    fun z N _ hO =>
      let y := (yQuot N hO).1
      let a := (orderOf y).factorization q.1
      y ^ (PadicInt.toZModPow a z).val
  have hy_ord_eq : ∀ (N : Subgroup G) [N.Normal] (hO : IsOpen (N : Set G)),
      orderOf (yQuot N hO).1 = q.1 ^ ((orderOf (yQuot N hO).1).factorization q.1) := by
    intro N _ hO
    rcases (yQuot N hO).2.2.1 with ⟨a, ha⟩
    rw [ha, q.2.1.factorization_pow, Finsupp.single_eq_same]
  have hsQuot_pow_eq : ∀ (z : PadicInt q.1) (N : Subgroup G) [N.Normal]
      (hO : IsOpen (N : Set G)) (c : ℕ),
      (orderOf (yQuot N hO).1).factorization q.1 ≤ c →
      (yQuot N hO).1 ^ (PadicInt.toZModPow c z).val = sQuot z N hO := by
    intro z N _ hO c hle
    set y := (yQuot N hO).1
    set a := (orderOf y).factorization q.1
    have hyqa : y ^ (q.1 ^ a) = 1 := by
      rw [← hy_ord_eq N hO, pow_orderOf_eq_one]
    have hcast : ZMod.castHom (pow_dvd_pow q.1 hle) (ZMod (q.1 ^ a)) (PadicInt.toZModPow c z) =
        PadicInt.toZModPow a z := PadicInt.cast_toZModPow a c hle z
    have hmod : (PadicInt.toZModPow c z).val % (q.1 ^ a) = (PadicInt.toZModPow a z).val := by
      have : NeZero (q.1 ^ a) := ⟨pow_ne_zero a q.2.1.ne_zero⟩
      have h1 : (((PadicInt.toZModPow c z).val : ℕ) : ZMod (q.1 ^ a)) = PadicInt.toZModPow a z := by
        rw [← hcast, ← map_natCast (ZMod.castHom (pow_dvd_pow q.1 hle) (ZMod (q.1 ^ a))),
          ZMod.natCast_zmod_val]
      rw [← ZMod.val_natCast, h1]
    change y ^ (PadicInt.toZModPow c z).val = y ^ (PadicInt.toZModPow a z).val
    rw [← Nat.div_add_mod (PadicInt.toZModPow c z).val (q.1 ^ a), pow_add, pow_mul, hyqa,
      one_pow, one_mul, hmod]
  have hs_compat : ∀ (z : PadicInt q.1) (N₁ N₂ : Subgroup G) [N₁.Normal]
      (hO₁ : IsOpen (N₁ : Set G)) [N₂.Normal] (hO₂ : IsOpen (N₂ : Set G)) (hle : N₁ ≤ N₂),
      QuotientGroup.map N₁ N₂ (MonoidHom.id G) (Subgroup.comap_id N₂ ▸ hle)
        (sQuot z N₁ hO₁) = sQuot z N₂ hO₂ := by
    intro z N₁ N₂ hN₁ hO₁ hN₂ hO₂ hle
    let f := QuotientGroup.map N₁ N₂ (MonoidHom.id G) (Subgroup.comap_id N₂ ▸ hle)
    have hf_y : f (yQuot N₁ hO₁).1 = (yQuot N₂ hO₂).1 :=
      hy_compat N₁ N₂ hO₁ hO₂ hle
    have ha_le : (orderOf (yQuot N₂ hO₂).1).factorization q.1 ≤
        (orderOf (yQuot N₁ hO₁).1).factorization q.1 := by
      have hd : orderOf (yQuot N₂ hO₂).1 ∣ orderOf (yQuot N₁ hO₁).1 :=
        hf_y ▸ orderOf_map_dvd f _
      rw [hy_ord_eq N₂ hO₂, hy_ord_eq N₁ hO₁] at hd
      exact (Nat.pow_dvd_pow_iff_le_right q.2.1.one_lt).mp hd
    change f ((yQuot N₁ hO₁).1 ^ _) = sQuot z N₂ hO₂
    rw [map_pow, hf_y]
    exact hsQuot_pow_eq z N₂ hO₂ _ ha_le
  have hs_mul : ∀ (z₁ z₂ : PadicInt q.1) (N : Subgroup G) [N.Normal]
      (hO : IsOpen (N : Set G)),
      sQuot (z₁ + z₂) N hO = sQuot z₁ N hO * sQuot z₂ N hO := by
    intro z₁ z₂ N hN hO
    set y := (yQuot N hO).1
    set a := (orderOf y).factorization q.1
    have hyqa : y ^ (q.1 ^ a) = 1 := by
      rw [← hy_ord_eq N hO, pow_orderOf_eq_one]
    change y ^ (PadicInt.toZModPow a (z₁ + z₂)).val =
      y ^ (PadicInt.toZModPow a z₁).val * y ^ (PadicInt.toZModPow a z₂).val
    rw [← pow_add, map_add, ZMod.val_add]
    have h1 := Nat.div_add_mod
      ((PadicInt.toZModPow a z₁).val + (PadicInt.toZModPow a z₂).val) (q.1 ^ a)
    conv_rhs => rw [← h1, pow_add, pow_mul, hyqa, one_pow, one_mul]
  let sObj : ∀ z : PadicInt q.1,
      {g : G // ∀ (N : Subgroup G) [N.Normal] (hO : IsOpen (N : Set G)),
        QuotientGroup.mk' N g = sQuot z N hO} :=
    fun z => Nonempty.some (nonempty_subtype.mpr
      (profinite_unique_lift_of_compatible hbasis (sQuot z) (hs_compat z)).exists)
  let s : Multiplicative (PadicInt q.1) →* G :=
    { toFun := fun x => (sObj (Multiplicative.toAdd x)).1
      map_one' :=
        (profinite_unique_lift_of_compatible hbasis (sQuot 0) (hs_compat 0)).unique
          (sObj 0).2 (fun N _ hO => by simp [sQuot])
      map_mul' := fun x₁ x₂ =>
        (profinite_unique_lift_of_compatible hbasis
          (sQuot (Multiplicative.toAdd x₁ + Multiplicative.toAdd x₂))
          (hs_compat _)).unique (sObj _).2 fun N _ hO => by
            rw [map_mul, (sObj (Multiplicative.toAdd x₁)).2 N hO,
              (sObj (Multiplicative.toAdd x₂)).2 N hO, hs_mul _ _ N hO] }
  have hs_cont : Continuous s := by
    refine continuous_of_continuousAt_one s (Filter.tendsto_def.mpr fun U hU => ?_)
    rw [map_one] at hU
    rcases hbasis U hU with ⟨N, hN, hO, hNU⟩
    have : N.Normal := hN
    set a := (orderOf (yQuot N hO).1).factorization q.1
    let V : Set (Multiplicative (PadicInt q.1)) :=
      (Multiplicative.toAdd) ⁻¹' ((PadicInt.toZModPow (p := q.1) a) ⁻¹' {0})
    have hVo : IsOpen V :=
      (isOpen_padicInt_toZModPow_fiber q.1 a 0).preimage continuous_toAdd
    refine Filter.mem_of_superset (hVo.mem_nhds (by simp [V])) fun x hx => ?_
    apply hNU
    have h0 : PadicInt.toZModPow a (Multiplicative.toAdd x) = 0 := hx
    have hmk : QuotientGroup.mk' N (s x) = 1 := by
      change QuotientGroup.mk' N (sObj (Multiplicative.toAdd x)).1 = 1
      rw [(sObj (Multiplicative.toAdd x)).2 N hO]
      simp [sQuot, a, h0]
    exact (QuotientGroup.eq_one_iff (s x)).mp hmk
  have hs_qpow : ∀ (z : PadicInt q.1) (N : Subgroup G) [N.Normal] (hO : IsOpen (N : Set G)),
      ∃ b : ℕ, orderOf (QuotientGroup.mk' N (s (Multiplicative.ofAdd z))) = q.1 ^ b := by
    intro z N hN hO
    rw [show s (Multiplicative.ofAdd z) = (sObj z).1 from rfl, (sObj z).2 N hO]
    rcases (yQuot N hO).2.2.1 with ⟨a, ha⟩
    have hd : orderOf (sQuot z N hO) ∣ q.1 ^ a := by
      refine orderOf_dvd_of_pow_eq_one ?_
      change ((yQuot N hO).1 ^
        (PadicInt.toZModPow ((orderOf (yQuot N hO).1).factorization q.1) z).val) ^ (q.1 ^ a) = 1
      rw [← pow_mul, mul_comm _ (q.1 ^ a), pow_mul, ← ha, pow_orderOf_eq_one, one_pow]
    rcases (Nat.dvd_prime_pow q.2.1).mp hd with ⟨b, _, hb⟩
    exact ⟨b, hb⟩
  have hs_proj_one : ∀ r : {r : ℕ // Nat.Prime r ∧ r ≠ p},
      Multiplicative.toAdd (π (s (Multiplicative.ofAdd 1))) r =
        if r = q then 1 else 0 := by
    intro r
    have hmod_all : ∀ k : ℕ,
        PadicInt.toZModPow k (Multiplicative.toAdd (π (s (Multiplicative.ofAdd 1))) r) =
          if r = q then 1 else 0 := by
      intro k
      let φrk : G →* Multiplicative (ZMod (r.1 ^ k)) :=
        { toFun := fun g =>
            Multiplicative.ofAdd (PadicInt.toZModPow k (Multiplicative.toAdd (π g) r))
          map_one' := by simp
          map_mul' := fun g₁ g₂ => by
            apply Multiplicative.toAdd.injective
            simp }
      let N : Subgroup G := φrk.ker
      have hN : N.Normal := φrk.normal_ker
      have hO : IsOpen (N : Set G) := by
        have hset : (N : Set G) =
            (fun g : G => Multiplicative.toAdd (π g) r) ⁻¹'
              ((PadicInt.toZModPow (p := r.1) k) ⁻¹' {0}) := by
          ext g
          change Multiplicative.ofAdd (PadicInt.toZModPow k (Multiplicative.toAdd (π g) r)) = 1 ↔
            PadicInt.toZModPow k (Multiplicative.toAdd (π g) r) = 0
          exact ofAdd_eq_one
        rw [hset]
        exact (isOpen_padicInt_toZModPow_fiber r.1 k 0).preimage
          ((continuous_mult_coord r).comp hπ_cont)
      let ψbar : G ⧸ N →* Multiplicative (ZMod (r.1 ^ k)) := QuotientGroup.kerLift φrk
      have hψ_inj : Function.Injective ψbar := QuotientGroup.kerLift_injective φrk
      have hs1_mk : QuotientGroup.mk' N (s (Multiplicative.ofAdd 1)) = (yQuot N hO).1 := by
        rw [show s (Multiplicative.ofAdd 1) = (sObj 1).1 from rfl, (sObj 1).2 N hO]
        set y := (yQuot N hO).1
        set a := (orderOf y).factorization q.1
        change y ^ (PadicInt.toZModPow a 1).val = y
        by_cases ha0 : a = 0
        · have hy1 : y = 1 := orderOf_eq_one_iff.mp
            (by rw [hy_ord_eq N hO, show (orderOf y).factorization q.1 = 0 from ha0, pow_zero])
          simp [hy1]
        · have h1lt : 1 < q.1 ^ a := one_lt_pow₀ q.2.1.one_lt ha0
          have : Fact (1 < q.1 ^ a) := ⟨h1lt⟩
          simp [map_one, ZMod.val_one]
      by_cases hrq : r = q
      · subst hrq
        simp only [↓reduceIte]
        have hcop := (yQuot N hO).2.2.2
        have hdiff_ord : ∃ d : ℕ,
            orderOf ((yQuot N hO).1 * (QuotientGroup.mk' N gq)⁻¹) = r.1 ^ d := by
          have hd : orderOf (ψbar ((yQuot N hO).1 * (QuotientGroup.mk' N gq)⁻¹)) ∣ r.1 ^ k := by
            refine orderOf_dvd_of_pow_eq_one ?_
            apply Multiplicative.toAdd.injective
            simp [toAdd_pow]
          have heq_o : orderOf (ψbar ((yQuot N hO).1 * (QuotientGroup.mk' N gq)⁻¹)) =
              orderOf ((yQuot N hO).1 * (QuotientGroup.mk' N gq)⁻¹) :=
            orderOf_injective ψbar hψ_inj _
          rw [heq_o] at hd
          rcases (Nat.dvd_prime_pow r.2.1).mp hd with ⟨d, _, hd'⟩
          exact ⟨d, hd'⟩
        rcases hdiff_ord with ⟨d, hd⟩
        have hd0 : d = 0 := by
          by_contra hd0
          rw [hd] at hcop
          exact Nat.not_coprime_of_dvd_of_dvd r.2.1.one_lt (dvd_pow_self r.1 hd0) dvd_rfl hcop
        have hy_eq : (yQuot N hO).1 = QuotientGroup.mk' N gq :=
          mul_inv_eq_one.mp (orderOf_eq_one_iff.mp (by rw [hd, hd0, pow_zero]))
        have hval := congrArg (fun u => Multiplicative.toAdd (ψbar u)) (hs1_mk.trans hy_eq)
        change PadicInt.toZModPow k (Multiplicative.toAdd (π (s (Multiplicative.ofAdd 1))) r) =
          PadicInt.toZModPow k (Multiplicative.toAdd (π gq) r) at hval
        rw [hval, hgq]
        simp [e_q]
      · simp only [hrq, ↓reduceIte]
        have hgq_N : QuotientGroup.mk' N gq = 1 := by
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
          change φrk gq = 1
          apply Multiplicative.toAdd.injective
          change PadicInt.toZModPow k (Multiplicative.toAdd (π gq) r) = 0
          rw [hgq]
          simp [e_q, hrq]
        rcases (yQuot N hO).2.1 with ⟨m, hm⟩
        have hy1 : (yQuot N hO).1 = 1 := by
          dsimp only at hm
          rw [← hm, hgq_N, one_zpow]
        have hval := congrArg (fun u => Multiplicative.toAdd (ψbar u)) (hs1_mk.trans hy1)
        rw [ψbar.map_one, toAdd_one] at hval
        exact hval
    have hdiff_zero : Multiplicative.toAdd (π (s (Multiplicative.ofAdd 1))) r -
        (if r = q then 1 else 0) = 0 := by
      by_contra hnz
      have hpos : 0 < ‖Multiplicative.toAdd (π (s (Multiplicative.ofAdd 1))) r -
          (if r = q then 1 else 0)‖ := norm_pos_iff.mpr hnz
      have hr1 : (1 : ℝ) < (r.1 : ℝ) := by exact_mod_cast r.2.1.one_lt
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
        (inv_nonneg.mpr (by positivity)) (inv_lt_one_of_one_lt₀ hr1)
      rcases (Metric.tendsto_atTop.mp ht) _ hpos with ⟨K, hK⟩
      have hmem : Multiplicative.toAdd (π (s (Multiplicative.ofAdd 1))) r -
          (if r = q then 1 else 0) ∈ Ideal.span {(r.1 : PadicInt r.1) ^ K} := by
        rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hmod_all K]
        split_ifs <;> simp
      have hle := (PadicInt.norm_le_pow_iff_mem_span_pow _ K).mpr hmem
      have hlt := hK K (le_refl K)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (by positivity)) K)]
        at hlt
      rw [zpow_neg, zpow_natCast, ← inv_pow] at hle
      linarith
    exact sub_eq_zero.mp hdiff_zero
  refine ⟨s, hs_cont, hs_qpow, fun z r => ?_⟩
  let fr : Multiplicative (PadicInt q.1) →* Multiplicative (PadicInt r.1) :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd (π (s x)) r)
      map_one' := by simp
      map_mul' := fun x₁ x₂ => by simp }
  have hfr_cont : Continuous fr :=
    continuous_ofAdd.comp ((continuous_mult_coord r).comp (hπ_cont.comp hs_cont))
  by_cases hrq : r = q
  · subst hrq
    simp only [↓reduceDIte, padicCast_rfl]
    have hlin := continuous_mulHom_padicInt_self fr hfr_cont z
    change Multiplicative.toAdd (fr (Multiplicative.ofAdd z)) = z
    rw [hlin]
    have h1 : Multiplicative.toAdd (fr (Multiplicative.ofAdd 1)) = 1 := by
      have hp1 := hs_proj_one r
      rw [if_pos rfl] at hp1
      exact hp1
    rw [h1, mul_one]
  · simp only [hrq, ↓reduceDIte]
    have hne : r.1 ≠ q.1 := fun h => hrq (Subtype.ext h)
    exact congrArg Multiplicative.toAdd
      (continuous_mulHom_padicInt_eq_one_of_ne hne fr hfr_cont (Multiplicative.ofAdd z))

private lemma zhat_eq_single_of_forall_ne {p : ℕ} (hp : p.Prime) (w : ZHat)
    (hw : ∀ q : {q : ℕ // Nat.Prime q}, q.1 ≠ p → w q = 0) :
    w = fun q => if h : q.1 = p then @padicCast p q.1 ⟨hp⟩ ⟨q.2⟩ h.symm (w ⟨p, hp⟩) else 0 := by
  funext ⟨q, hqpr⟩
  dsimp only
  by_cases hq : q = p
  · subst hq
    have : Fact q.Prime := ⟨hp⟩
    rw [dif_pos rfl, padicCast_rfl]
  · rw [dif_neg hq]
    exact hw ⟨q, hqpr⟩ hq

/-- Bijectivity criterion for the assembled morphism `Multiplicative ZHat →* G` in a central
profinite `ℤ_[p]`-extension of `Multiplicative (PrimeComplement p)`. -/
private lemma central_profinite_bijective (p : ℕ) [hp : Fact p.Prime] {G : Type*} [Group G]
    (H : Subgroup G) (φH : ↥H ≃* Multiplicative (PadicInt p))
    (π : G →* Multiplicative (PrimeComplement p)) (hπ_ker : π.ker = H)
    (sP : Multiplicative (PadicInt p) →* G) (hsP_def : ∀ x, sP x = (φH.symm x).1)
    (Θ : Multiplicative ZHat →* G)
    (hΘ_p : ∀ zp : PadicInt p,
      Θ (Multiplicative.ofAdd fun q => if h : q.1 = p then padicCast h.symm zp else 0) =
        sP (Multiplicative.ofAdd zp))
    (hΘ_proj : ∀ (w : ZHat) (r : {r : ℕ // Nat.Prime r ∧ r ≠ p}),
      Multiplicative.toAdd (π (Θ (Multiplicative.ofAdd w))) r = w ⟨r.1, r.2.1⟩) :
    Function.Bijective Θ := by
  refine ⟨fun x₁ x₂ heq => ?_, fun g => ?_⟩
  · have h1 : Θ (x₁ * x₂⁻¹) = 1 := by rw [map_mul, map_inv, heq, mul_inv_cancel]
    have hw_ne : ∀ q : {q : ℕ // Nat.Prime q}, q.1 ≠ p →
        Multiplicative.toAdd (x₁ * x₂⁻¹) q = 0 := fun q hq => by
      have hpr := hΘ_proj (Multiplicative.toAdd (x₁ * x₂⁻¹)) ⟨q.1, q.2, hq⟩
      rw [ofAdd_toAdd, h1, map_one, toAdd_one] at hpr
      exact hpr.symm
    have hw_eq := zhat_eq_single_of_forall_ne hp.out (Multiplicative.toAdd (x₁ * x₂⁻¹)) hw_ne
    have hsP1 : sP (Multiplicative.ofAdd (Multiplicative.toAdd (x₁ * x₂⁻¹) ⟨p, hp.out⟩)) = 1 := by
      rw [← hΘ_p, ← hw_eq, ofAdd_toAdd]
      exact h1
    have hφ1 :
        φH.symm (Multiplicative.ofAdd (Multiplicative.toAdd (x₁ * x₂⁻¹) ⟨p, hp.out⟩)) = 1 :=
      Subtype.ext ((hsP_def _).symm.trans hsP1)
    have hwp : Multiplicative.toAdd (x₁ * x₂⁻¹) ⟨p, hp.out⟩ = 0 :=
      congrArg Multiplicative.toAdd (φH.symm.injective (hφ1.trans (map_one φH.symm).symm))
    have hw0 : Multiplicative.toAdd (x₁ * x₂⁻¹) = 0 := by
      funext ⟨q, hqpr⟩
      by_cases hq : q = p
      · have hqp : (⟨q, hqpr⟩ : {q : ℕ // Nat.Prime q}) = ⟨p, hp.out⟩ := Subtype.ext hq
        rw [hqp]
        exact hwp
      · exact hw_ne ⟨q, hqpr⟩ hq
    exact mul_inv_eq_one.mp (Multiplicative.toAdd.injective hw0)
  · let w₀ : ZHat := fun q =>
      if hq : q.1 ≠ p then Multiplicative.toAdd (π g) ⟨q.1, q.2, hq⟩ else 0
    have hker : g * (Θ (Multiplicative.ofAdd w₀))⁻¹ ∈ H := by
      rw [← hπ_ker, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
      apply Multiplicative.toAdd.injective
      funext r
      rw [hΘ_proj w₀ r]
      dsimp only [w₀]
      rw [dif_pos r.2.2]
    let zp : PadicInt p :=
      Multiplicative.toAdd (φH ⟨g * (Θ (Multiplicative.ofAdd w₀))⁻¹, hker⟩)
    let wp : ZHat := fun q => if h : q.1 = p then padicCast h.symm zp else 0
    refine ⟨Multiplicative.ofAdd (wp + w₀), ?_⟩
    rw [ofAdd_add, map_mul, hΘ_p zp, hsP_def]
    have hsP_eq : (φH.symm (Multiplicative.ofAdd zp)).1 =
        g * (Θ (Multiplicative.ofAdd w₀))⁻¹ :=
      congrArg Subtype.val (φH.symm_apply_apply ⟨_, hker⟩)
    rw [hsP_eq, inv_mul_cancel_right]

/-- Central profinite extension theorem: let `p` be a prime and `G` a compact Hausdorff topological
group whose identity neighborhoods possess a basis of open normal subgroups. If `H ≤ G` is a central
subgroup with `H ≃ₜ* Multiplicative (PadicInt p)` and `π : G →* Multiplicative (PrimeComplement p)`
is a continuous surjective homomorphism with `π.ker = H`, then `G ≃ₜ* Multiplicative ZHat`. -/
theorem central_profinite_extension_iso_zhat (p : ℕ) [hp : Fact p.Prime]
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (hbasis : ∀ U ∈ nhds (1 : G), ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ (N : Set G) ⊆ U)
    (H : Subgroup G) (hH_center : ∀ h ∈ H, ∀ g : G, h * g = g * h)
    (hH_iso : Nonempty (↥H ≃ₜ* Multiplicative (PadicInt p)))
    (π : G →* Multiplicative (PrimeComplement p)) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hπ_ker : π.ker = H) :
    Nonempty (G ≃ₜ* Multiplicative ZHat) := by
  classical
  rcases hH_iso with ⟨φH⟩
  let sP : Multiplicative (PadicInt p) →* G := H.subtype.comp φH.symm.toMonoidHom
  have hsP_cont : Continuous sP := continuous_subtype_val.comp φH.symm.continuous
  have hsP_mem : ∀ x, sP x ∈ H := fun x => (φH.symm x).2
  let secData : ∀ q : {q : ℕ // Nat.Prime q ∧ q ≠ p},
      {s : Multiplicative (PadicInt q.1) →* G //
        Continuous s ∧
        (∀ (z : PadicInt q.1) (N : Subgroup G) [N.Normal], IsOpen (N : Set G) →
          ∃ b : ℕ, orderOf (QuotientGroup.mk' N (s (Multiplicative.ofAdd z))) = q.1 ^ b) ∧
        (∀ z : PadicInt q.1, ∀ r : {r : ℕ // Nat.Prime r ∧ r ≠ p},
          Multiplicative.toAdd (π (s (Multiplicative.ofAdd z))) r =
            if h : r = q then padicCast (congrArg Subtype.val h).symm z else 0)} :=
    fun q => Nonempty.some (nonempty_subtype.mpr
      (profinite_qPrimary_section hbasis π hπ_cont hπ_surj q))
  let sQ : ∀ q : {q : ℕ // Nat.Prime q ∧ q ≠ p}, Multiplicative (PadicInt q.1) →* G :=
    fun q => (secData q).1
  have hsQ_comm : ∀ (q₁ q₂ : {q : ℕ // Nat.Prime q ∧ q ≠ p})
      (x₁ : Multiplicative (PadicInt q₁.1)) (x₂ : Multiplicative (PadicInt q₂.1)),
      Commute (sQ q₁ x₁) (sQ q₂ x₂) := by
    intro q₁ q₂ x₁ x₂
    by_cases hqq : q₁ = q₂
    · subst hqq
      rw [commute_iff_eq, ← map_mul, ← map_mul, mul_comm]
    · set a := sQ q₁ x₁
      set b := sQ q₂ x₂
      set c := a * b * a⁻¹ * b⁻¹
      have hc_H : c ∈ H := by
        rw [← hπ_ker, MonoidHom.mem_ker]
        simp only [c, map_mul, map_inv]
        rw [mul_comm (π a) (π b)]
        group
      have hc_cent : ∀ g : G, c * g = g * c := hH_center c hc_H
      have hpow_clean : ∀ m : ℕ, a ^ m * b * (a ^ m)⁻¹ * b⁻¹ = c ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hab : a * b = c * b * a := by
            simp only [c]
            group
          have hamb : a ^ m * b = c ^ m * b * a ^ m := by
            have := congrArg (fun t => t * b * a ^ m) ih
            simpa [mul_assoc] using this
          have hcm_a : a * c ^ m = c ^ m * a :=
            (Commute.pow_left (hc_cent a) m).symm
          have hnext : a ^ (m + 1) * b = c ^ (m + 1) * b * a ^ (m + 1) := by
            calc a ^ (m + 1) * b
                = a * (a ^ m * b) := by rw [pow_succ', mul_assoc]
              _ = (a * c ^ m) * b * a ^ m := by rw [hamb]; group
              _ = c ^ m * (a * b) * a ^ m := by rw [hcm_a]; group
              _ = c ^ (m + 1) * b * a ^ (m + 1) := by
                  rw [hab, pow_succ, pow_succ']
                  group
          calc a ^ (m + 1) * b * (a ^ (m + 1))⁻¹ * b⁻¹
              = c ^ (m + 1) * b * (a ^ (m + 1) * (a ^ (m + 1))⁻¹) * b⁻¹ := by
                  rw [hnext]; group
            _ = c ^ (m + 1) := by simp
      have ha_tend : Filter.Tendsto (fun n : ℕ => a ^ (q₁.1 ^ n)) Filter.atTop (nhds 1) := by
        have h1 : ∀ n : ℕ, a ^ (q₁.1 ^ n) =
            sQ q₁ (Multiplicative.ofAdd (((q₁.1 : PadicInt q₁.1) ^ n) *
              Multiplicative.toAdd x₁)) := by
          intro n
          rw [← map_pow]
          congr 1
          apply Multiplicative.toAdd.injective
          rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, Nat.cast_pow]
        simp_rw [h1]
        have ht0 : Filter.Tendsto
            (fun n : ℕ => Multiplicative.ofAdd
              (((q₁.1 : PadicInt q₁.1) ^ n) * Multiplicative.toAdd x₁))
            Filter.atTop (nhds 1) :=
          (continuous_ofAdd.tendsto 0).comp
            (padicInt_tendsto_p_pow_mul q₁.1 (Multiplicative.toAdd x₁))
        simpa [sQ, Function.comp_def] using ((secData q₁).2.1.tendsto 1).comp ht0
      have hc_tend : Filter.Tendsto (fun n : ℕ => c ^ (q₁.1 ^ n)) Filter.atTop (nhds 1) := by
        have hfn : Continuous (fun g : G => g * b * g⁻¹ * b⁻¹) :=
          (((continuous_id.mul continuous_const).mul continuous_inv).mul continuous_const)
        have ht1 := (hfn.tendsto 1).comp ha_tend
        simp only [one_mul, inv_one] at ht1
        simpa [Function.comp_def, hpow_clean] using ht1
      let cH : ↥H := ⟨c, hc_H⟩
      have hcH_tend : Filter.Tendsto (fun n : ℕ => cH ^ (q₁.1 ^ n)) Filter.atTop (nhds 1) := by
        rw [tendsto_subtype_rng]
        simpa [Function.comp_def] using hc_tend
      have hz_tend : Filter.Tendsto
          (fun n : ℕ => ((q₁.1 : PadicInt p) ^ n) * Multiplicative.toAdd (φH cH))
          Filter.atTop (nhds 0) := by
        have ht1' : Filter.Tendsto (fun n : ℕ => φH (cH ^ (q₁.1 ^ n))) Filter.atTop (nhds 1) := by
          have h0 : Filter.Tendsto (fun n : ℕ => φH (cH ^ (q₁.1 ^ n)))
              Filter.atTop (nhds (φH 1)) := (φH.continuous.tendsto 1).comp hcH_tend
          rwa [map_one] at h0
        have ht2 := (continuous_toAdd.tendsto 1).comp ht1'
        simp only [toAdd_one] at ht2
        have heq_n : ∀ n : ℕ,
            Multiplicative.toAdd (φH (cH ^ (q₁.1 ^ n))) =
              ((q₁.1 : PadicInt p) ^ n) * Multiplicative.toAdd (φH cH) := by
          intro n
          rw [map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_pow]
        simpa [Function.comp_def, heq_n] using ht2
      have hndvd : ¬ p ∣ q₁.1 := fun hd =>
        q₁.2.2 ((Nat.prime_dvd_prime_iff_eq hp.out q₁.2.1).mp hd).symm
      have hz0 : Multiplicative.toAdd (φH cH) = 0 :=
        padicInt_eq_zero_of_tendsto_coprime_pow_mul hndvd hz_tend
      have hcH1 : cH = 1 :=
        φH.injective ((Multiplicative.toAdd.injective hz0).trans (map_one φH).symm)
      have hc1 : c = 1 := congrArg Subtype.val hcH1
      rw [commute_iff_eq]
      have h1 : a * b * a⁻¹ = b := mul_inv_eq_one.mp hc1
      exact mul_inv_eq_iff_eq_mul.mp h1
  have hsQ_vanish : ∀ (N : Subgroup G) [N.Normal] (hO : IsOpen (N : Set G))
      (q : {q : ℕ // Nat.Prime q ∧ q ≠ p}) (z : PadicInt q.1),
      ¬ q.1 ∣ Nat.card (G ⧸ N) → QuotientGroup.mk' N (sQ q (Multiplicative.ofAdd z)) = 1 := by
    intro N hN hO q z hnd
    have : Finite (G ⧸ N) := finite_quotient_of_isOpen N hO
    let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
    rcases (secData q).2.2.1 z N hO with ⟨b, hb⟩
    have hd : q.1 ^ b ∣ Nat.card (G ⧸ N) := by
      rw [Nat.card_eq_fintype_card, ← hb]
      exact orderOf_dvd_card
    rcases Nat.eq_zero_or_pos b with rfl | hbpos
    · exact orderOf_eq_one_iff.mp (by simpa using hb)
    · exact False.elim (hnd (dvd_trans (dvd_pow_self q.1 hbpos.ne') hd))
  let termG : ZHat → ℕ → G := fun w r =>
    if hr : r.Prime ∧ r ≠ p then
      sQ ⟨r, hr⟩ (Multiplicative.ofAdd (w ⟨r, hr.1⟩))
    else 1
  have htermG_zero : ∀ r : ℕ, termG 0 r = 1 := fun r => by
    by_cases hr : r.Prime ∧ r ≠ p <;> simp [termG, hr]
  have htermG_mul : ∀ (w₁ w₂ : ZHat) (r : ℕ),
      termG (w₁ + w₂) r = termG w₁ r * termG w₂ r := fun w₁ w₂ r => by
    by_cases hr : r.Prime ∧ r ≠ p
    · rw [show termG (w₁ + w₂) r = _ from dif_pos hr,
        show termG w₁ r = _ from dif_pos hr,
        show termG w₂ r = _ from dif_pos hr, Pi.add_apply, ofAdd_add, map_mul]
    · simp [termG, dif_neg hr]
  have htermG_comm : ∀ (u₁ u₂ : ZHat) (r₁ r₂ : ℕ),
      Commute (termG u₁ r₁) (termG u₂ r₂) := fun u₁ u₂ r₁ r₂ => by
    by_cases hr₁ : r₁.Prime ∧ r₁ ≠ p <;> by_cases hr₂ : r₂.Prime ∧ r₂ ≠ p
    · rw [show termG u₁ r₁ = _ from dif_pos hr₁, show termG u₂ r₂ = _ from dif_pos hr₂]
      exact hsQ_comm ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ _ _
    · simp [termG, dif_neg hr₂]
    · simp [termG, dif_neg hr₁]
    · simp [termG, dif_neg hr₁]
  have hlist_zero : ∀ L : List ℕ, (L.map (termG 0)).prod = 1 := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih => simp [htermG_zero a, ih]
  have hlist_mul : ∀ (w₁ w₂ : ZHat) (L : List ℕ),
      (L.map (termG (w₁ + w₂))).prod = (L.map (termG w₁)).prod * (L.map (termG w₂)).prod := by
    intro w₁ w₂ L
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        List.map_cons, List.prod_cons, htermG_mul w₁ w₂ a, ih]
      have hc : Commute (termG w₂ a) (L.map (termG w₁)).prod :=
        Commute.list_prod_right _ _ fun x hx => by
          rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
          exact htermG_comm w₂ w₁ a r
      simp only [mul_assoc]
      congr 1
      rw [← mul_assoc, hc.eq, mul_assoc]
  have hlist_erase_one : ∀ (N : Subgroup G) [N.Normal] (f : ℕ → G ⧸ N) (L : List ℕ) (a : ℕ),
      (∀ x ∈ L, ∀ y ∈ L, Commute (f x) (f y)) →
      a ∈ L → (L.map f).prod = f a * ((L.erase a).map f).prod := by
    intro N _ f L a hcomm ha
    induction L with
    | nil => cases ha
    | cons b L ih =>
      by_cases hab : b = a
      · subst hab
        simp [List.erase_cons_head]
      · have haL : a ∈ L := (List.mem_cons.mp ha).resolve_left (Ne.symm hab)
        rw [List.erase_cons_tail (by simp [hab]), List.map_cons, List.prod_cons,
          List.map_cons, List.prod_cons,
          ih (fun x hx y hy => hcomm x (List.mem_cons_of_mem b hx) y
            (List.mem_cons_of_mem b hy)) haL,
          ← mul_assoc,
          (hcomm b (List.mem_cons_self ..) a (List.mem_cons_of_mem b haL)).eq,
          mul_assoc]
  have hlist_sub_nodup : ∀ (N : Subgroup G) [N.Normal] (f : ℕ → G ⧸ N) (L₁ L₂ : List ℕ),
      L₁.Nodup → L₂.Nodup → (∀ x ∈ L₁, x ∈ L₂) →
      (∀ x ∈ L₂, ∀ y ∈ L₂, Commute (f x) (f y)) →
      (∀ x ∈ L₂, x ∉ L₁ → f x = 1) →
      (L₁.map f).prod = (L₂.map f).prod := by
    intro N _ f L₁
    induction L₁ with
    | nil =>
      intro L₂ _ _ _ _ h1
      symm
      exact List.prod_eq_one fun y hy => by
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact h1 x hx List.not_mem_nil
    | cons a L₁ ih =>
      intro L₂ hnd₁ hnd₂ hsub hcomm h1
      rcases List.nodup_cons.mp hnd₁ with ⟨haL₁, hnd₁'⟩
      have haL₂ : a ∈ L₂ := hsub a (List.mem_cons_self ..)
      rw [hlist_erase_one N f L₂ a hcomm haL₂, List.map_cons, List.prod_cons]
      congr 1
      refine ih (L₂.erase a) hnd₁' (hnd₂.erase a) (fun x hx => ?_)
        (fun x hx y hy => hcomm x (List.mem_of_mem_erase hx) y (List.mem_of_mem_erase hy))
        (fun x hx hxnot => h1 x (List.mem_of_mem_erase hx) fun hxc => ?_)
      · have hxa : x ≠ a := fun h => haL₁ (h ▸ hx)
        exact hnd₂.mem_erase_iff.mpr ⟨hxa, hsub x (List.mem_cons_of_mem a hx)⟩
      · rcases List.mem_cons.mp hxc with rfl | hx1
        · exact hnd₂.not_mem_erase hx
        · exact hxnot hx1
  let finProd : ZHat → Finset ℕ → G := fun w S =>
    sP (Multiplicative.ofAdd (w ⟨p, hp.out⟩)) * ((S.sort (· ≤ ·)).map (termG w)).prod
  have hfinProd_zero : ∀ S : Finset ℕ, finProd 0 S = 1 := fun S => by
    simp [finProd, hlist_zero]
  have hfinProd_mul : ∀ (w₁ w₂ : ZHat) (S : Finset ℕ),
      finProd (w₁ + w₂) S = finProd w₁ S * finProd w₂ S := by
    intro w₁ w₂ S
    have hP_comm : Commute (sP (Multiplicative.ofAdd (w₂ ⟨p, hp.out⟩)))
        (((S.sort (· ≤ ·)).map (termG w₁)).prod) :=
      hH_center _ (hsP_mem _) _
    change sP (Multiplicative.ofAdd (w₁ ⟨p, hp.out⟩ + w₂ ⟨p, hp.out⟩)) *
        (((S.sort (· ≤ ·)).map (termG (w₁ + w₂))).prod) =
      (sP (Multiplicative.ofAdd (w₁ ⟨p, hp.out⟩)) *
        (((S.sort (· ≤ ·)).map (termG w₁)).prod)) *
      (sP (Multiplicative.ofAdd (w₂ ⟨p, hp.out⟩)) *
        (((S.sort (· ≤ ·)).map (termG w₂)).prod))
    rw [ofAdd_add, map_mul, hlist_mul w₁ w₂]
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc (((S.sort (· ≤ ·)).map (termG w₁)).prod), hP_comm.symm.eq, mul_assoc]
  have hfinProd_superset : ∀ (w : ZHat) (N : Subgroup G) [N.Normal] (hO : IsOpen (N : Set G))
      (S : Finset ℕ), (Nat.card (G ⧸ N)).primeFactors ⊆ S →
      QuotientGroup.mk' N (finProd w S) =
        QuotientGroup.mk' N (finProd w (Nat.card (G ⧸ N)).primeFactors) := by
    intro w N hN hO S hsub
    have : Finite (G ⧸ N) := finite_quotient_of_isOpen N hO
    let fterm : ℕ → G ⧸ N := fun r => QuotientGroup.mk' N (termG w r)
    have hmap : ∀ A : Finset ℕ,
        QuotientGroup.mk' N (finProd w A) =
          QuotientGroup.mk' N (sP (Multiplicative.ofAdd (w ⟨p, hp.out⟩))) *
            ((A.sort (· ≤ ·)).map fterm).prod := by
      intro A
      simp only [finProd, map_mul, map_list_prod, List.map_map]
      rfl
    rw [hmap S, hmap (Nat.card (G ⧸ N)).primeFactors]
    congr 1
    symm
    refine hlist_sub_nodup N fterm ((Nat.card (G ⧸ N)).primeFactors.sort (· ≤ ·)) (S.sort (· ≤ ·))
      (Finset.sort_nodup _ _) (Finset.sort_nodup _ _)
      (fun r hr => (Finset.mem_sort _).mpr (hsub ((Finset.mem_sort _).mp hr)))
      (fun x _ y _ => (htermG_comm w w x y).map (QuotientGroup.mk' N))
      (fun r _ hrnot => ?_)
    have hrnot' : r ∉ (Nat.card (G ⧸ N)).primeFactors :=
      fun hm => hrnot ((Finset.mem_sort _).mpr hm)
    by_cases hr : r.Prime ∧ r ≠ p
    · change QuotientGroup.mk' N (termG w r) = 1
      rw [show termG w r = _ from dif_pos hr]
      refine hsQ_vanish N hO ⟨r, hr⟩ _ fun hd => hrnot' ?_
      exact Nat.mem_primeFactors.mpr ⟨hr.1, hd, Nat.card_pos.ne'⟩
    · simp [fterm, termG, dif_neg hr]
  let thetaQuot : ZHat → ∀ (N : Subgroup G) [N.Normal], IsOpen (N : Set G) → G ⧸ N :=
    fun w N _ _ => QuotientGroup.mk' N (finProd w (Nat.card (G ⧸ N)).primeFactors)
  have htheta_compat : ∀ (w : ZHat) (N₁ N₂ : Subgroup G) [N₁.Normal]
      (hO₁ : IsOpen (N₁ : Set G)) [N₂.Normal] (hO₂ : IsOpen (N₂ : Set G)) (hle : N₁ ≤ N₂),
      QuotientGroup.map N₁ N₂ (MonoidHom.id G) (Subgroup.comap_id N₂ ▸ hle)
        (thetaQuot w N₁ hO₁) = thetaQuot w N₂ hO₂ := by
    intro w N₁ N₂ hN₁ hO₁ hN₂ hO₂ hle
    let S : Finset ℕ := (Nat.card (G ⧸ N₁)).primeFactors ∪ (Nat.card (G ⧸ N₂)).primeFactors
    change QuotientGroup.map N₁ N₂ (MonoidHom.id G) (Subgroup.comap_id N₂ ▸ hle)
        (QuotientGroup.mk' N₁ (finProd w (Nat.card (G ⧸ N₁)).primeFactors)) =
      QuotientGroup.mk' N₂ (finProd w (Nat.card (G ⧸ N₂)).primeFactors)
    rw [← hfinProd_superset w N₁ hO₁ S Finset.subset_union_left,
      ← hfinProd_superset w N₂ hO₂ S Finset.subset_union_right]
    rfl
  let thetaObj : ∀ w : ZHat,
      {g : G // ∀ (N : Subgroup G) [N.Normal] (hO : IsOpen (N : Set G)),
        QuotientGroup.mk' N g = thetaQuot w N hO} :=
    fun w => Nonempty.some (nonempty_subtype.mpr
      (profinite_unique_lift_of_compatible hbasis (thetaQuot w) (htheta_compat w)).exists)
  let Θ : Multiplicative ZHat →* G :=
    { toFun := fun x => (thetaObj (Multiplicative.toAdd x)).1
      map_one' :=
        (profinite_unique_lift_of_compatible hbasis (thetaQuot 0) (htheta_compat 0)).unique
          (thetaObj 0).2 fun N _ _ => by
            change QuotientGroup.mk' N 1 = QuotientGroup.mk' N (finProd 0 _)
            rw [hfinProd_zero]
      map_mul' := fun x₁ x₂ =>
        (profinite_unique_lift_of_compatible hbasis
          (thetaQuot (Multiplicative.toAdd x₁ + Multiplicative.toAdd x₂))
          (htheta_compat _)).unique (thetaObj _).2 fun N _ hO => by
            rw [map_mul, (thetaObj _).2 N hO, (thetaObj _).2 N hO]
            simp only [thetaQuot, ← map_mul, hfinProd_mul] }
  have hΘ_cont : Continuous Θ := by
    refine continuous_of_continuousAt_one Θ (Filter.tendsto_def.mpr fun U hU => ?_)
    rw [map_one] at hU
    rcases hbasis U hU with ⟨N, hN, hO, hNU⟩
    let S := (Nat.card (G ⧸ N)).primeFactors
    have hlist_cont : ∀ L : List ℕ,
        Continuous (fun x : Multiplicative ZHat =>
          (L.map (termG (Multiplicative.toAdd x))).prod) := by
      intro L
      induction L with
      | nil => exact continuous_const
      | cons r L ih =>
        simp only [List.map_cons, List.prod_cons]
        refine Continuous.mul ?_ ih
        by_cases hr : r.Prime ∧ r ≠ p
        · have heq : (fun x : Multiplicative ZHat => termG (Multiplicative.toAdd x) r) =
              fun x : Multiplicative ZHat => sQ ⟨r, hr⟩ (Multiplicative.ofAdd
                ((Multiplicative.toAdd x : ZHat) ⟨r, hr.1⟩)) :=
            funext fun _ => dif_pos hr
          rw [heq]
          exact (secData ⟨r, hr⟩).2.1.comp
            (continuous_ofAdd.comp (continuous_mult_coord (f := Subtype.val) ⟨r, hr.1⟩))
        · have heq : (fun x : Multiplicative ZHat => termG (Multiplicative.toAdd x) r) =
              fun _ => (1 : G) := funext fun _ => dif_neg hr
          rw [heq]
          exact continuous_const
    have hfp_cont : Continuous (fun x : Multiplicative ZHat =>
        finProd (Multiplicative.toAdd x) S) :=
      (hsP_cont.comp (continuous_ofAdd.comp
        (continuous_mult_coord (f := Subtype.val) ⟨p, hp.out⟩))).mul
        (hlist_cont (S.sort (· ≤ ·)))
    let V : Set (Multiplicative ZHat) :=
      (fun x => finProd (Multiplicative.toAdd x) S) ⁻¹' (N : Set G)
    have hVo : IsOpen V := hO.preimage hfp_cont
    have h1V : (1 : Multiplicative ZHat) ∈ V := by
      change finProd 0 S ∈ N
      rw [hfinProd_zero]
      exact N.one_mem
    refine Filter.mem_of_superset (hVo.mem_nhds h1V) fun x hx => hNU ?_
    have hmk : QuotientGroup.mk' N (Θ x) =
        QuotientGroup.mk' N (finProd (Multiplicative.toAdd x) S) :=
      (thetaObj (Multiplicative.toAdd x)).2 N hO
    have hmk1 : QuotientGroup.mk' N (finProd (Multiplicative.toAdd x) S) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hx
    exact (QuotientGroup.eq_one_iff (Θ x)).mp (hmk.trans hmk1)
  have hΘ_p : ∀ z : PadicInt p,
      Θ (Multiplicative.ofAdd fun q =>
        if h : q.1 = p then padicCast h.symm z else 0) =
        sP (Multiplicative.ofAdd z) := by
    intro z
    set wz : ZHat := fun q => if h : q.1 = p then padicCast h.symm z else 0
    refine (profinite_unique_lift_of_compatible hbasis (thetaQuot wz) (htheta_compat wz)).unique
      (thetaObj wz).2 fun N _ _ => ?_
    change QuotientGroup.mk' N (sP (Multiplicative.ofAdd z)) =
      QuotientGroup.mk' N (finProd wz _)
    congr 1
    have hpz : wz ⟨p, hp.out⟩ = z := by simp [wz, padicCast_rfl]
    have hprod1 : (((Nat.card (G ⧸ N)).primeFactors.sort (· ≤ ·)).map (termG wz)).prod = 1 := by
      refine List.prod_eq_one fun y hy => ?_
      rcases List.mem_map.mp hy with ⟨r, _, rfl⟩
      by_cases hr : r.Prime ∧ r ≠ p
      · rw [show termG wz r = _ from dif_pos hr]
        have hwzr : wz ⟨r, hr.1⟩ = 0 := dif_neg hr.2
        rw [hwzr, ofAdd_zero, map_one]
      · exact dif_neg hr
    simp [finProd, hpz, hprod1]
  have hΘ_proj : ∀ (w : ZHat) (r : {r : ℕ // Nat.Prime r ∧ r ≠ p}),
      Multiplicative.toAdd (π (Θ (Multiplicative.ofAdd w))) r = w ⟨r.1, r.2.1⟩ := by
    intro w r
    have hmod : ∀ k : ℕ,
        PadicInt.toZModPow k (Multiplicative.toAdd (π (Θ (Multiplicative.ofAdd w))) r) =
          PadicInt.toZModPow k (w ⟨r.1, r.2.1⟩) := by
      intro k
      rcases Nat.eq_zero_or_pos k with rfl | _
      · have : Subsingleton (ZMod (r.1 ^ 0)) := by
          change Subsingleton (ZMod 1)
          infer_instance
        exact Subsingleton.elim _ _
      let φrk : G →* Multiplicative (ZMod (r.1 ^ k)) :=
        { toFun := fun g =>
            Multiplicative.ofAdd (PadicInt.toZModPow k (Multiplicative.toAdd (π g) r))
          map_one' := by simp
          map_mul' := fun _ _ => by
            apply Multiplicative.toAdd.injective
            simp }
      let N : Subgroup G := φrk.ker
      have hN : N.Normal := φrk.normal_ker
      have hO : IsOpen (N : Set G) := by
        have hset : (N : Set G) =
            (fun g : G => Multiplicative.toAdd (π g) r) ⁻¹'
              ((PadicInt.toZModPow (p := r.1) k) ⁻¹' {0}) := by
          ext g
          exact ofAdd_eq_one
        rw [hset]
        exact (isOpen_padicInt_toZModPow_fiber r.1 k 0).preimage
          ((continuous_mult_coord r).comp hπ_cont)
      let S : Finset ℕ := (Nat.card (G ⧸ N)).primeFactors ∪ {r.1}
      have hmk : QuotientGroup.mk' N (Θ (Multiplicative.ofAdd w)) =
          QuotientGroup.mk' N (finProd w S) :=
        ((thetaObj w).2 N hO).trans
          (hfinProd_superset w N hO S Finset.subset_union_left).symm
      have hφeq : φrk (Θ (Multiplicative.ofAdd w)) = φrk (finProd w S) :=
        congrArg (QuotientGroup.kerLift φrk) hmk
      have hπsP :
          Multiplicative.toAdd (π (sP (Multiplicative.ofAdd (w ⟨p, hp.out⟩)))) r = 0 := by
        have h1 : π (sP (Multiplicative.ofAdd (w ⟨p, hp.out⟩))) = 1 := by
          rw [← MonoidHom.mem_ker, hπ_ker]
          exact hsP_mem _
        rw [h1]
        rfl
      have hval := congrArg Multiplicative.toAdd hφeq
      change PadicInt.toZModPow k (Multiplicative.toAdd (π (Θ (Multiplicative.ofAdd w))) r) =
        PadicInt.toZModPow k (Multiplicative.toAdd (π (finProd w S)) r) at hval
      rw [hval]
      congr 1
      have htoAdd_list : ∀ L : List ℕ,
          Multiplicative.toAdd (π ((L.map (termG w)).prod)) r =
            (L.map fun x => Multiplicative.toAdd (π (termG w x)) r).sum := by
        intro L
        induction L with
        | nil => simp
        | cons x L ih =>
          rw [List.map_cons, List.prod_cons, map_mul, toAdd_mul, Pi.add_apply, ih,
            List.map_cons, List.sum_cons]
      simp only [finProd, map_mul, toAdd_mul, Pi.add_apply, hπsP, zero_add, htoAdd_list]
      have hsum_fn : ∀ x : ℕ, Multiplicative.toAdd (π (termG w x)) r =
          if x = r.1 then w ⟨r.1, r.2.1⟩ else 0 := by
        intro x
        by_cases hxr : x = r.1
        · subst hxr
          rw [if_pos rfl, show termG w r.1 = _ from dif_pos r.2]
          have hsec := (secData r).2.2.2 (w ⟨r.1, r.2.1⟩) r
          rw [dif_pos rfl, padicCast_rfl] at hsec
          exact hsec
        · rw [if_neg hxr]
          by_cases hx : x.Prime ∧ x ≠ p
          · rw [show termG w x = _ from dif_pos hx]
            have hrne : r ≠ ⟨x, hx⟩ := fun h => hxr (congrArg Subtype.val h).symm
            have hsec := (secData ⟨x, hx⟩).2.2.2 (w ⟨x, hx.1⟩) r
            rw [dif_neg hrne] at hsec
            exact hsec
          · rw [show termG w x = 1 from dif_neg hx, map_one, toAdd_one]
            rfl
      have hrS : r.1 ∈ S.sort (· ≤ ·) :=
        (Finset.mem_sort _).mpr (Finset.mem_union_right _ (Finset.mem_singleton_self r.1))
      have hsum_single : ∀ L : List ℕ, L.Nodup → r.1 ∈ L →
          (L.map fun x => if x = r.1 then w ⟨r.1, r.2.1⟩ else 0).sum = w ⟨r.1, r.2.1⟩ := by
        intro L hnd hmem
        induction L with
        | nil => cases hmem
        | cons a L ih =>
          rcases List.nodup_cons.mp hnd with ⟨haL, hnd'⟩
          by_cases har : a = r.1
          · rw [List.map_cons, List.sum_cons, if_pos har]
            have h0 : (L.map fun x => if x = r.1 then w ⟨r.1, r.2.1⟩ else 0).sum = 0 :=
              List.sum_eq_zero fun y hy => by
                rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
                have hxa : x ≠ r.1 := fun h => haL (har ▸ h ▸ hx)
                exact if_neg hxa
            rw [h0, add_zero]
          · have hrL : r.1 ∈ L := (List.mem_cons.mp hmem).resolve_left (Ne.symm har)
            simp only [List.map_cons, List.sum_cons, har, ↓reduceIte, zero_add]
            exact ih hnd' hrL
      simp_rw [hsum_fn]
      exact hsum_single (S.sort (· ≤ ·)) (Finset.sort_nodup _ _) hrS
    by_contra hne
    have hpos :
        0 < ‖Multiplicative.toAdd (π (Θ (Multiplicative.ofAdd w))) r - w ⟨r.1, r.2.1⟩‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hr1 : (1 : ℝ) < (r.1 : ℝ) := by exact_mod_cast r.2.1.one_lt
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr (by positivity)) (inv_lt_one_of_one_lt₀ hr1)
    rcases (Metric.tendsto_atTop.mp ht) _ hpos with ⟨K, hK⟩
    have hmem : Multiplicative.toAdd (π (Θ (Multiplicative.ofAdd w))) r - w ⟨r.1, r.2.1⟩ ∈
        Ideal.span {(r.1 : PadicInt r.1) ^ K} := by
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hmod K, sub_self]
    have hle := (PadicInt.norm_le_pow_iff_mem_span_pow _ K).mpr hmem
    have hlt := hK K (le_refl K)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (by positivity)) K)]
      at hlt
    rw [zpow_neg, zpow_natCast, ← inv_pow] at hle
    linarith
  have hΘ_bij : Function.Bijective Θ :=
    central_profinite_bijective p H φH.toMulEquiv π hπ_ker sP (fun _ => rfl) Θ hΘ_p hΘ_proj
  have : CompactSpace (Multiplicative ZHat) := inferInstanceAs (CompactSpace ZHat)
  exact ⟨(continuousMulEquivOfBijective Θ hΘ_bij hΘ_cont).symm⟩

/-! ### Part II: Krull-topology transfer and the exact quasi-finite descent criterion -/

/-- Conjugation homomorphism on Galois groups induced by `e : Ω₁ ≃ₐ[K] Ω₂`. -/
private def krullConjHom {K Ω₁ Ω₂ : Type*} [Field K] [Field Ω₁] [Field Ω₂]
    [Algebra K Ω₁] [Algebra K Ω₂] (e : Ω₁ ≃ₐ[K] Ω₂) :
    (Ω₁ ≃ₐ[K] Ω₁) →* (Ω₂ ≃ₐ[K] Ω₂) where
  toFun σ := (e.symm.trans σ).trans e
  map_one' := AlgEquiv.ext fun x => e.apply_symm_apply x
  map_mul' σ τ := AlgEquiv.ext fun x => by
    change e (σ (τ (e.symm x))) = e (σ (e.symm (e (τ (e.symm x)))))
    rw [e.symm_apply_apply]

private lemma krullConjHom_continuous {K Ω₁ Ω₂ : Type*} [Field K] [Field Ω₁] [Field Ω₂]
    [Algebra K Ω₁] [Algebra K Ω₂] (e : Ω₁ ≃ₐ[K] Ω₂) :
    Continuous (krullConjHom e) := by
  refine continuous_of_continuousAt_one (krullConjHom e) (Filter.tendsto_def.mpr fun U hU => ?_)
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  rcases hU with ⟨E, hEfin, hEU⟩
  have : FiniteDimensional K E := hEfin
  let E' : IntermediateField K Ω₁ := E.map e.symm.toAlgHom
  have : FiniteDimensional K ↥E' :=
    Module.Finite.equiv (E.equivMap e.symm.toAlgHom).toLinearEquiv
  have hE'open : IsOpen (E'.fixingSubgroup : Set (Ω₁ ≃ₐ[K] Ω₁)) :=
    IntermediateField.fixingSubgroup_isOpen E'
  refine Filter.mem_of_superset (hE'open.mem_nhds E'.fixingSubgroup.one_mem)
    fun σ hσ => hEU ?_
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  intro y hy
  change e (σ (e.symm y)) = y
  have hmem : e.symm y ∈ E' := ⟨y, hy, rfl⟩
  rw [hσ (e.symm y) hmem, e.apply_symm_apply]

/-- Any `K`-algebra equivalence `e : Ω₁ ≃ₐ[K] Ω₂` induces a topological group isomorphism
`(Ω₁ ≃ₐ[K] Ω₁) ≃ₜ* (Ω₂ ≃ₐ[K] Ω₂)` in the Krull topology. -/
private def krullConjEquiv {K Ω₁ Ω₂ : Type*} [Field K] [Field Ω₁] [Field Ω₂]
    [Algebra K Ω₁] [Algebra K Ω₂] (e : Ω₁ ≃ₐ[K] Ω₂) :
    (Ω₁ ≃ₐ[K] Ω₁) ≃ₜ* (Ω₂ ≃ₐ[K] Ω₂) where
  toFun := krullConjHom e
  invFun := krullConjHom e.symm
  left_inv σ := AlgEquiv.ext fun x => by
    change e.symm (e (σ (e.symm (e x)))) = σ x
    rw [e.symm_apply_apply, e.symm_apply_apply]
  right_inv τ := AlgEquiv.ext fun y => by
    change e (e.symm (τ (e (e.symm y)))) = τ y
    rw [e.apply_symm_apply, e.apply_symm_apply]
  map_mul' := (krullConjHom e).map_mul'
  continuous_toFun := krullConjHom_continuous e
  continuous_invFun := krullConjHom_continuous e.symm

/-- Canonical topological group isomorphism `Field.absoluteGaloisGroup K ≃ₜ* (Ω ≃ₐ[K] Ω)` for any
algebraic closure `Ω` of `K`. -/
private noncomputable def absGaloisGroupEquiv (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]
    [IsAlgClosure K Ω] :
    Field.absoluteGaloisGroup K ≃ₜ* (Ω ≃ₐ[K] Ω) :=
  krullConjEquiv (IsAlgClosure.equiv K (AlgebraicClosure K) Ω)

/-- Restricting scalars from `E` to `K` in a field tower `K ≤ E ≤ Ω` with `Algebra.IsAlgebraic E Ω`
is continuous for the Krull topologies. -/
private lemma galRestrictScalars_continuous (K E Ω : Type*) [Field K] [Field E] [Field Ω]
    [Algebra K E] [Algebra E Ω] [Algebra K Ω] [IsScalarTower K E Ω]
    [Algebra.IsAlgebraic E Ω] :
    Continuous (fun σ : Ω ≃ₐ[E] Ω =>
      ({ σ.toRingEquiv with
          commutes' := fun c => by
            rw [IsScalarTower.algebraMap_apply K E Ω c]
            exact σ.commutes (algebraMap K E c) } : Ω ≃ₐ[K] Ω)) := by
  let ι₀ : (Ω ≃ₐ[E] Ω) →* (Ω ≃ₐ[K] Ω) :=
    { toFun := fun σ =>
        { σ.toRingEquiv with
          commutes' := fun c => by
            rw [IsScalarTower.algebraMap_apply K E Ω c]
            exact σ.commutes (algebraMap K E c) }
      map_one' := AlgEquiv.ext fun _ => rfl
      map_mul' := fun _ _ => AlgEquiv.ext fun _ => rfl }
  refine continuous_of_continuousAt_one ι₀ (Filter.tendsto_def.mpr fun U hU => ?_)
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  rcases hU with ⟨F, hFfin, hFU⟩
  let b := Module.Basis.ofVectorSpace K F
  have : Finite (Module.Basis.ofVectorSpaceIndex K F) :=
    Module.Finite.finite_basis b
  let S : Set Ω := Set.range fun i : Module.Basis.ofVectorSpaceIndex K F => (b i : Ω)
  have : S.Finite := Set.finite_range _
  let FE : IntermediateField E Ω := IntermediateField.adjoin E S
  have : FiniteDimensional E FE :=
    IntermediateField.finiteDimensional_adjoin fun z _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := E) z).isIntegral
  refine Filter.mem_of_superset (FE.fixingSubgroup_isOpen.mem_nhds FE.fixingSubgroup.one_mem)
    fun σ hσ => hFU ?_
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  let fixedK : Submodule K F :=
    { carrier := {y : F | (ι₀ σ) y.1 = y.1}
      zero_mem' := map_zero (ι₀ σ)
      add_mem' := fun {a₁ a₂} ha hb => by
        change (ι₀ σ) (a₁.1 + a₂.1) = a₁.1 + a₂.1
        rw [map_add, ha, hb]
      smul_mem' := fun c {a₁} ha => by
        change (ι₀ σ) (c • a₁.1) = c • a₁.1
        rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, ha] }
  have htop : fixedK = ⊤ :=
    top_unique (b.span_eq ▸ Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact hσ (b i : Ω) (IntermediateField.subset_adjoin E S ⟨i, rfl⟩)))
  exact fun x hx => show (⟨x, hx⟩ : F) ∈ fixedK from htop ▸ Submodule.mem_top

/-- Hausdorffness of `Gal(Ω/K)` when `Ω/K` is algebraic. -/
private lemma gal_t2Space (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] : T2Space (Ω ≃ₐ[K] Ω) :=
  krullTopology_t2 (K := K) (L := Ω)

/-- If `K ≤ E ≤ Ω` is a scalar tower of fields and `IsGalois E Ω`, then `(Ω ≃ₐ[E] Ω)` is
topologically isomorphic to the fixing subgroup of `E` in `(Ω ≃ₐ[K] Ω)`. -/
private noncomputable def galTowerTopEquiv (K E Ω : Type*) [Field K] [Field E] [Field Ω]
    [Algebra K E] [Algebra E Ω] [Algebra K Ω] [IsScalarTower K E Ω]
    [Algebra.IsAlgebraic K Ω] [IsGalois E Ω] :
    (Ω ≃ₐ[E] Ω) ≃ₜ* ↥((IsScalarTower.toAlgHom K E Ω).fieldRange.fixingSubgroup) := by
  set Eimg : IntermediateField K Ω := (IsScalarTower.toAlgHom K E Ω).fieldRange
  let ι : (Ω ≃ₐ[E] Ω) →* ↥Eimg.fixingSubgroup :=
    { toFun := fun σ =>
        ⟨{ σ.toRingEquiv with
            commutes' := fun c => by
              rw [IsScalarTower.algebraMap_apply K E Ω c]
              exact σ.commutes (algebraMap K E c) },
          by
            rw [IntermediateField.mem_fixingSubgroup_iff]
            rintro _ ⟨x, rfl⟩
            exact σ.commutes x⟩
      map_one' := Subtype.ext (AlgEquiv.ext fun _ => rfl)
      map_mul' := fun _ _ => Subtype.ext (AlgEquiv.ext fun _ => rfl) }
  have hbij : Function.Bijective ι := by
    refine ⟨fun _ _ h => AlgEquiv.ext fun x => AlgEquiv.congr_fun (congrArg Subtype.val h) x,
      fun ⟨τ, hτ⟩ => ?_⟩
    rw [IntermediateField.mem_fixingSubgroup_iff] at hτ
    exact ⟨{ τ.toRingEquiv with commutes' := fun x => hτ (algebraMap E Ω x) ⟨x, rfl⟩ },
      Subtype.ext (AlgEquiv.ext fun _ => rfl)⟩
  have : Algebra.IsAlgebraic E Ω := Algebra.IsAlgebraic.tower_top (K := K) (L := E) (A := Ω)
  have hcont : Continuous ι :=
    Continuous.subtype_mk (galRestrictScalars_continuous K E Ω) _
  have : T2Space (Ω ≃ₐ[K] Ω) := gal_t2Space K Ω
  have : T2Space ↥Eimg.fixingSubgroup := inferInstance
  exact continuousMulEquivOfBijective ι hbij hcont

/-- In a Galois extension `Ω / K`, the Krull topology on `Gal(Ω / K)` has a basis of open normal
subgroups at `1`. -/
private lemma gal_nhds_one_open_normal_basis (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]
    [IsGalois K Ω] :
    ∀ U ∈ nhds (1 : Ω ≃ₐ[K] Ω),
      ∃ N : Subgroup (Ω ≃ₐ[K] Ω), N.Normal ∧ IsOpen (N : Set (Ω ≃ₐ[K] Ω)) ∧
        (N : Set (Ω ≃ₐ[K] Ω)) ⊆ U := by
  intro U hU
  rw [krullTopology_mem_nhds_one_iff_of_normal] at hU
  rcases hU with ⟨E, hEfin, hEnorm, hEU⟩
  have hEgal : IsGalois K E :=
    { to_isSeparable := Algebra.IsSeparable.of_algHom K Ω E.val
      to_normal := hEnorm }
  exact ⟨E.fixingSubgroup, (InfiniteGalois.normal_iff_isGalois E).mpr hEgal,
    E.fixingSubgroup_isOpen, hEU⟩

/-- For a Galois tower `K ≤ L ≤ Ω` (`Normal K L`, `IsGalois K Ω`), restriction
`AlgEquiv.restrictNormalHom L : Gal(Ω/K) →* Gal(L/K)` is continuous. -/
private lemma restrictNormalHom_continuous {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [IsGalois K Ω] (L : IntermediateField K Ω) [Normal K L] :
    Continuous (AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L) := by
  refine continuous_of_continuousAt_one _ (Filter.tendsto_def.mpr fun U hU => ?_)
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  rcases hU with ⟨E, hEfin, hEU⟩
  have : FiniteDimensional K E := hEfin
  let EΩ : IntermediateField K Ω := E.map L.val
  have : FiniteDimensional K ↥EΩ := Module.Finite.equiv (E.equivMap L.val).toLinearEquiv
  refine Filter.mem_of_superset (EΩ.fixingSubgroup_isOpen.mem_nhds EΩ.fixingSubgroup.one_mem)
    fun σ hσ => hEU ?_
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  intro y hy
  apply Subtype.ext
  exact (AlgEquiv.restrictNormal_commutes σ L y).trans (hσ y.1 ⟨y, hy, rfl⟩)

/-- A subfield of a perfect field fixed by any collection of ring endomorphisms of an overfield is
itself perfect. -/
private lemma perfectField_of_fixed_subfield {L Ω : Type*} [Field L] [PerfectField L]
    [Field Ω] [Algebra L Ω] (S : Set (Ω →+* Ω)) (K : Subfield L)
    (hK : ∀ x : L, x ∈ K ↔ ∀ σ ∈ S, σ (algebraMap L Ω x) = algebraMap L Ω x) :
    PerfectField (↥K) := by
  rcases CharP.exists (↥K) with ⟨q, hqK⟩
  have hqL : CharP L q := (RingHom.charP_iff_charP K.subtype q).mp hqK
  rcases CharP.char_is_prime_or_zero (↥K) q with hqp | rfl
  · have : Fact q.Prime := ⟨hqp⟩
    have : PerfectRing (↥K) q :=
      PerfectRing.ofSurjective (↥K) q fun x => by
        rcases surjective_frobenius L q x.1 with ⟨y, hy⟩
        have hyK : y ∈ K := by
          rw [hK]
          intro σ hσ
          have : CharP Ω q := charP_of_injective_algebraMap (algebraMap L Ω).injective q
          have hpow : (σ (algebraMap L Ω y) - algebraMap L Ω y) ^ q = 0 := by
            rw [sub_pow_char, ← map_pow, ← map_pow]
            change σ (algebraMap L Ω (y ^ q)) - algebraMap L Ω (y ^ q) = 0
            change y ^ q = x.1 at hy
            rw [hy, (hK x.1).mp x.2 σ hσ, sub_self]
          exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)
        exact ⟨⟨y, hyK⟩, Subtype.ext hy⟩
    exact PerfectRing.toPerfectField (↥K) q
  · have : CharZero (↥K) := CharP.charP_to_charZero (↥K)
    infer_instance

/-- Every algebraic closure of a field `L` is also an algebraic closure of any subfield
`K : Subfield L` over which `L` is algebraic. -/
private lemma isAlgClosure_of_subfield {L Ω : Type*} [Field L] [Field Ω] [Algebra L Ω]
    [IsAlgClosure L Ω] (K : Subfield L) (halg : Algebra.IsAlgebraic (↥K) L) :
    IsAlgClosure (↥K) Ω :=
  have : Algebra.IsAlgebraic (↥K) L := halg
  have : Algebra.IsAlgebraic L Ω := IsAlgClosure.isAlgebraic
  { isAlgClosed := IsAlgClosure.isAlgClosed L
    isAlgebraic := Algebra.IsAlgebraic.trans (↥K) L Ω }

/-- If `K₁ ≤ K₂` are subfields of `L` and `Algebra.IsAlgebraic ↥K₁ L`, then
`Algebra.IsAlgebraic ↥K₂ L`. -/
private lemma isAlgebraic_of_subfield_le {L : Type*} [Field L] {K₁ K₂ : Subfield L}
    (hle : K₁ ≤ K₂) (halg : Algebra.IsAlgebraic (↥K₁) L) :
    Algebra.IsAlgebraic (↥K₂) L :=
  ⟨fun x => by
    rcases halg.isAlgebraic x with ⟨P, hP0, hPx⟩
    refine ⟨P.map (Subfield.inclusion hle), Polynomial.map_ne_zero hP0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hPx⟩

/-- Every algebraic closure of a perfect field is Galois. -/
private lemma isGalois_of_perfect_closure (K Ω : Type*) [Field K] [PerfectField K]
    [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] : IsGalois K Ω :=
  have : Normal K Ω := IsAlgClosure.normal K Ω
  { to_isSeparable := inferInstance, to_normal := this }

/-- Restricting scalars on `Ω ≃ₐ[·] Ω` along an inclusion `K₁ ≤ K₂` of subfields of `L` (with `L/K₁`
algebraic) is continuous. -/
private lemma galSubfieldRestrict_continuous {L Ω : Type*} [Field L] [Field Ω] [Algebra L Ω]
    [IsAlgClosure L Ω] {K₁ K₂ : Subfield L} (hle : K₁ ≤ K₂)
    (halg₁ : Algebra.IsAlgebraic (↥K₁) L) :
    Continuous (fun σ : Ω ≃ₐ[↥K₂] Ω =>
      ({ σ.toRingEquiv with commutes' := fun c => σ.commutes ⟨c.1, hle c.2⟩ } : Ω ≃ₐ[↥K₁] Ω)) := by
  have : IsAlgClosure (↥K₂) Ω :=
    isAlgClosure_of_subfield K₂ (isAlgebraic_of_subfield_le hle halg₁)
  have : Algebra.IsAlgebraic (↥K₂) Ω := IsAlgClosure.isAlgebraic
  exact @galRestrictScalars_continuous (↥K₁) (↥K₂) Ω _ _ _
    (Subfield.inclusion hle).toAlgebra _ _
    (@IsScalarTower.of_algebraMap_eq (↥K₁) (↥K₂) Ω _ _ _
      (Subfield.inclusion hle).toAlgebra _ _ fun _ => rfl) _

/-- For subfields `K₁ ≤ K₂` of `L` such that every `σ : Ω ≃ₐ[↥K₁] Ω` fixes `K₂`, restriction of
scalars gives a topological group isomorphism `(Ω ≃ₐ[↥K₂] Ω) ≃ₜ* (Ω ≃ₐ[↥K₁] Ω)`. -/
private noncomputable def galSubfieldLeTopEquiv {L Ω : Type*} [Field L] [Field Ω] [Algebra L Ω]
    [IsAlgClosure L Ω] {K₁ K₂ : Subfield L} (hle : K₁ ≤ K₂)
    (halg₁ : Algebra.IsAlgebraic (↥K₁) L) [IsGalois (↥K₂) Ω]
    (hfix : ∀ (σ : Ω ≃ₐ[↥K₁] Ω) (x : ↥K₂), σ (algebraMap L Ω x.1) = algebraMap L Ω x.1) :
    (Ω ≃ₐ[↥K₂] Ω) ≃ₜ* (Ω ≃ₐ[↥K₁] Ω) := by
  have : IsAlgClosure (↥K₁) Ω := isAlgClosure_of_subfield K₁ halg₁
  have : Algebra.IsAlgebraic (↥K₁) Ω := IsAlgClosure.isAlgebraic
  let res : (Ω ≃ₐ[↥K₂] Ω) →* (Ω ≃ₐ[↥K₁] Ω) :=
    { toFun := fun σ => { σ.toRingEquiv with commutes' := fun c => σ.commutes ⟨c.1, hle c.2⟩ }
      map_one' := AlgEquiv.ext fun _ => rfl
      map_mul' := fun _ _ => AlgEquiv.ext fun _ => rfl }
  have hbij : Function.Bijective res :=
    ⟨fun _ _ h => AlgEquiv.ext fun x => AlgEquiv.congr_fun h x,
      fun τ => ⟨{ τ.toRingEquiv with commutes' := fun c => hfix τ c },
        AlgEquiv.ext fun _ => rfl⟩⟩
  have : T2Space (Ω ≃ₐ[↥K₁] Ω) := gal_t2Space (↥K₁) Ω
  exact continuousMulEquivOfBijective res hbij (galSubfieldRestrict_continuous hle halg₁)

/-- For subfields `K₁ ≤ K₂` of `L` where `K₁` is perfect, `W ≤ Ω ≃ₐ[↥K₁] Ω` is a closed subgroup
containing the fixing subgroup of `L`, and `K₂ = {x : L | ∀ σ ∈ W, σ x = x}`, restriction of
scalars gives a topological group isomorphism `(Ω ≃ₐ[↥K₂] Ω) ≃ₜ* ↥W`. -/
private noncomputable def galSubfieldFixedSubgroupEquiv {L Ω : Type*} [Field L] [Field Ω]
    [Algebra L Ω] [IsAlgClosure L Ω] {K₁ K₂ : Subfield L} (hle : K₁ ≤ K₂)
    (halg₁ : Algebra.IsAlgebraic (↥K₁) L) [IsGalois (↥K₁) Ω] [IsGalois (↥K₂) Ω]
    (W : Subgroup (Ω ≃ₐ[↥K₁] Ω)) (hW_closed : IsClosed (W : Set (Ω ≃ₐ[↥K₁] Ω)))
    (hLW : (IsScalarTower.toAlgHom (↥K₁) L Ω).fieldRange.fixingSubgroup ≤ W)
    (hK₂ : ∀ x : L, x ∈ K₂ ↔ ∀ σ ∈ W, σ (algebraMap L Ω x) = algebraMap L Ω x) :
    (Ω ≃ₐ[↥K₂] Ω) ≃ₜ* ↥W := by
  have : IsAlgClosure (↥K₁) Ω := isAlgClosure_of_subfield K₁ halg₁
  have : Algebra.IsAlgebraic (↥K₁) Ω := IsAlgClosure.isAlgebraic
  let F₂ : IntermediateField (↥K₁) Ω := IntermediateField.fixedField W
  have hF₂_eq : ∀ z : Ω, z ∈ F₂ ↔ ∃ x : ↥K₂, algebraMap L Ω x.1 = z := by
    intro z
    rw [IntermediateField.mem_fixedField_iff]
    refine ⟨fun hz => ?_, fun ⟨x, hx⟩ σ hσ => hx ▸ (hK₂ x.1).mp x.2 σ hσ⟩
    let Lf := (IsScalarTower.toAlgHom (↥K₁) L Ω).fieldRange
    have hzL : z ∈ Lf := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup Lf, IntermediateField.mem_fixedField_iff]
      exact fun σ hσ => hz σ (hLW hσ)
    rcases hzL with ⟨y, rfl⟩
    exact ⟨⟨y, (hK₂ y).mpr hz⟩, rfl⟩
  have hfixW : F₂.fixingSubgroup = W := InfiniteGalois.fixingSubgroup_fixedField ⟨W, hW_closed⟩
  let res : (Ω ≃ₐ[↥K₂] Ω) →* ↥W :=
    { toFun := fun σ =>
        ⟨{ σ.toRingEquiv with commutes' := fun c => σ.commutes ⟨c.1, hle c.2⟩ },
          hfixW ▸ (F₂.mem_fixingSubgroup_iff _).mpr fun z hz => by
            rcases (hF₂_eq z).mp hz with ⟨x, rfl⟩
            exact σ.commutes x⟩
      map_one' := Subtype.ext (AlgEquiv.ext fun _ => rfl)
      map_mul' := fun _ _ => Subtype.ext (AlgEquiv.ext fun _ => rfl) }
  have hbij : Function.Bijective res :=
    ⟨fun _ _ h => AlgEquiv.ext fun z => AlgEquiv.congr_fun (congrArg Subtype.val h) z,
      fun ⟨τ, hτ⟩ =>
        ⟨{ τ.toRingEquiv with commutes' := fun x => (hK₂ x.1).mp x.2 τ hτ },
          Subtype.ext (AlgEquiv.ext fun _ => rfl)⟩⟩
  have hcont : Continuous res :=
    Continuous.subtype_mk (galSubfieldRestrict_continuous hle halg₁) _
  have : T2Space (Ω ≃ₐ[↥K₁] Ω) := gal_t2Space (↥K₁) Ω
  have : T2Space ↥W := inferInstance
  exact continuousMulEquivOfBijective res hbij hcont

/-- Necessary and sufficient Galois-descent criterion for MathOverflow 388593: a perfect field `L`
whose absolute Galois group is topologically isomorphic to `Multiplicative ℤ_[p]` admits a
quasi-finite subfield `K` over which `L` is algebraic if and only if `L` admits a central
prime-to-`p` complement descent (that is, `L` is Galois over a perfect subfield `K₀` with
`Gal(L/K₀) ≃ₜ* Multiplicative (PrimeComplement p)` and `Gal(AlgebraicClosure L / L)` central in
`Gal(AlgebraicClosure L / K₀)`). -/
theorem admitsAlgebraicQuasiFiniteSubfield_iff (p : ℕ) [hp : Fact p.Prime]
    (L : Type) [Field L] [PerfectField L] (hL : HasZpAbsoluteGaloisGroup p L) :
    AdmitsAlgebraicQuasiFiniteSubfield L ↔ AdmitsCentralPrimeComplementDescent p L := by
  set Ω := AlgebraicClosure L
  rcases hL with ⟨φL⟩
  constructor
  · rintro ⟨K, halg, ⟨φK⟩⟩
    have : Algebra.IsAlgebraic (↥K) L := halg
    have : IsAlgClosure (↥K) Ω := isAlgClosure_of_subfield K halg
    have : Algebra.IsAlgebraic (↥K) Ω := IsAlgClosure.isAlgebraic
    let φKΩ : (Ω ≃ₐ[↥K] Ω) ≃ₜ* Multiplicative ZHat :=
      (absGaloisGroupEquiv (↥K) Ω).symm.trans φK
    -- Step 1: Pass from K to its inseparable closure K_ins ≤ L (fixed field in L of Gal(Ω/K)).
    let Kins : Subfield L :=
      { carrier := {x : L | ∀ σ : Ω ≃ₐ[↥K] Ω, σ (algebraMap L Ω x) = algebraMap L Ω x}
        zero_mem' := fun σ => by simp
        one_mem' := fun σ => by simp
        add_mem' := fun {a b} ha hb σ => by simp [map_add, ha σ, hb σ]
        neg_mem' := fun {a} ha σ => by simp [map_neg, ha σ]
        mul_mem' := fun {a b} ha hb σ => by simp [map_mul, ha σ, hb σ]
        inv_mem' := fun {a} ha σ => by simp [map_inv₀, ha σ] }
    have hKle : K ≤ Kins := fun x hx σ => σ.commutes ⟨x, hx⟩
    have : PerfectField (↥Kins) :=
      perfectField_of_fixed_subfield (Set.range fun σ : Ω ≃ₐ[↥K] Ω => σ.toRingEquiv.toRingHom)
        Kins fun x => ⟨fun hx _ ⟨σ, hσ⟩ => hσ ▸ hx σ, fun hx σ => hx _ ⟨σ, rfl⟩⟩
    have halg_ins : Algebra.IsAlgebraic (↥Kins) L := isAlgebraic_of_subfield_le hKle halg
    have : Algebra.IsAlgebraic (↥Kins) L := halg_ins
    have : IsAlgClosure (↥Kins) Ω := isAlgClosure_of_subfield Kins halg_ins
    have : Algebra.IsAlgebraic (↥Kins) Ω := IsAlgClosure.isAlgebraic
    have hKins_gal : IsGalois (↥Kins) Ω := isGalois_of_perfect_closure (↥Kins) Ω
    have : IsGalois (↥Kins) Ω := hKins_gal
    -- Restricting scalars identifies Gal(Ω/K_ins) ≃ₜ* Gal(Ω/K) ≃ₜ* Multiplicative ZHat.
    let resInsEquiv : (Ω ≃ₐ[↥Kins] Ω) ≃ₜ* (Ω ≃ₐ[↥K] Ω) :=
      @galSubfieldLeTopEquiv L Ω _ _ _ _ K Kins hKle halg hKins_gal fun σ x => x.2 σ
    let ψZ : (Ω ≃ₐ[↥Kins] Ω) ≃ₜ* Multiplicative ZHat := resInsEquiv.trans φKΩ
    -- Step 2: Classify the image U of Gal(Ω/L) in ZHat and take V = p^e ℤ_p × ∏_{q ≠ p} ℤ_q.
    let Lf : IntermediateField (↥Kins) Ω := (IsScalarTower.toAlgHom (↥Kins) L Ω).fieldRange
    let Hsub : Subgroup (Ω ≃ₐ[↥Kins] Ω) := Lf.fixingSubgroup
    have : IsGalois L Ω := inferInstance
    let eHL : ↥Hsub ≃ₜ* Multiplicative (PadicInt p) :=
      (galTowerTopEquiv (↥Kins) L Ω).symm.trans φL
    let U : Subgroup (Multiplicative ZHat) := Hsub.map ψZ.toMonoidHom
    let eHU : ↥Hsub ≃ₜ* ↥U :=
      { (ψZ.toMulEquiv.subgroupMap Hsub) with
        continuous_toFun := Continuous.subtype_mk (ψZ.continuous.comp continuous_subtype_val) _
        continuous_invFun :=
          Continuous.subtype_mk (ψZ.symm.continuous.comp continuous_subtype_val) _ }
    rcases (zhat_closed_zp_subgroup_classification p U ⟨eHU.symm.trans eHL⟩).2 with
      ⟨e, V, _, hV_closed, hUV, _, πV, hπV_cont, hπV_surj, hπV_ker⟩
    -- Step 3: Pull V back to W ≤ Gal(Ω/K_ins) and set K₀ = L^W ≤ L (killing the Z/p^e Z factor).
    let W : Subgroup (Ω ≃ₐ[↥Kins] Ω) := V.comap ψZ.toMonoidHom
    have hW_closed : IsClosed (W : Set (Ω ≃ₐ[↥Kins] Ω)) := hV_closed.preimage ψZ.continuous
    have hHW : Hsub ≤ W := fun σ hσ => hUV ⟨σ, hσ, rfl⟩
    let K₀ : Subfield L :=
      { carrier := {x : L | ∀ σ ∈ W, σ (algebraMap L Ω x) = algebraMap L Ω x}
        zero_mem' := fun σ _ => by simp
        one_mem' := fun σ _ => by simp
        add_mem' := fun {a b} ha hb σ hσ => by simp [map_add, ha σ hσ, hb σ hσ]
        neg_mem' := fun {a} ha σ hσ => by simp [map_neg, ha σ hσ]
        mul_mem' := fun {a b} ha hb σ hσ => by simp [map_mul, ha σ hσ, hb σ hσ]
        inv_mem' := fun {a} ha σ hσ => by simp [map_inv₀, ha σ hσ] }
    have hKins_le : Kins ≤ K₀ := fun x hx σ _ => σ.commutes ⟨x, hx⟩
    have hK₀_perf : PerfectField (↥K₀) :=
      perfectField_of_fixed_subfield
        (Set.range fun σ : ↥W => σ.1.toRingEquiv.toRingHom) K₀ fun x =>
          ⟨fun hx _ ⟨σ, hσ⟩ => hσ ▸ hx σ.1 σ.2, fun hx σ hσ => hx _ ⟨⟨σ, hσ⟩, rfl⟩⟩
    have : PerfectField (↥K₀) := hK₀_perf
    have halg₀ : Algebra.IsAlgebraic (↥K₀) L := isAlgebraic_of_subfield_le hKins_le halg_ins
    have : Algebra.IsAlgebraic (↥K₀) L := halg₀
    have : IsAlgClosure (↥K₀) Ω := isAlgClosure_of_subfield K₀ halg₀
    have : Algebra.IsAlgebraic (↥K₀) Ω := IsAlgClosure.isAlgebraic
    have hK₀_gal : IsGalois (↥K₀) Ω := isGalois_of_perfect_closure (↥K₀) Ω
    have : IsGalois (↥K₀) Ω := hK₀_gal
    let eK₀W : (Ω ≃ₐ[↥K₀] Ω) ≃ₜ* ↥W :=
      @galSubfieldFixedSubgroupEquiv L Ω _ _ _ _ Kins K₀ hKins_le halg_ins hKins_gal hK₀_gal
        W hW_closed hHW fun _ => Iff.rfl
    have hG₀_comm : ∀ σ τ : Ω ≃ₐ[↥K₀] Ω, σ * τ = τ * σ := by
      intro σ τ
      apply eK₀W.injective
      apply Subtype.ext
      apply ψZ.injective
      simp only [map_mul, Subgroup.coe_mul]
      exact mul_comm _ _
    let L₀ : IntermediateField (↥K₀) Ω := (IsScalarTower.toAlgHom (↥K₀) L Ω).fieldRange
    have hL₀_norm : L₀.fixingSubgroup.Normal :=
      ⟨fun n hn g => by rwa [hG₀_comm g n, mul_inv_cancel_right]⟩
    have hL₀_gal : IsGalois (↥K₀) ↥L₀ := (InfiniteGalois.normal_iff_isGalois L₀).mp hL₀_norm
    let eLL₀ : L ≃ₐ[↥K₀] ↥L₀ :=
      AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom (↥K₀) L Ω)
    have : IsGalois (↥K₀) ↥L₀ := hL₀_gal
    have hK₀L_gal : IsGalois (↥K₀) L := IsGalois.of_algEquiv eLL₀.symm
    -- Build Gal(L/K₀) ≃ₜ* Multiplicative (PrimeComplement p) via W ≃ₜ* V and πV.
    have heWV_inv : ∀ v : ↥V, ψZ.symm v.1 ∈ W := fun v => by
      change ψZ (ψZ.symm v.1) ∈ V
      rw [ψZ.apply_symm_apply]
      exact v.2
    let eWV : ↥W ≃ₜ* ↥V :=
      { toFun := fun w => ⟨ψZ w.1, w.2⟩
        invFun := fun v => ⟨ψZ.symm v.1, heWV_inv v⟩
        left_inv := fun w => Subtype.ext (ψZ.symm_apply_apply w.1)
        right_inv := fun v => Subtype.ext (ψZ.apply_symm_apply v.1)
        map_mul' := fun _ _ => Subtype.ext (map_mul ψZ _ _)
        continuous_toFun :=
          Continuous.subtype_mk (ψZ.continuous.comp continuous_subtype_val) fun w => w.2
        continuous_invFun :=
          Continuous.subtype_mk (ψZ.symm.continuous.comp continuous_subtype_val) heWV_inv }
    let π₀ : (Ω ≃ₐ[↥K₀] Ω) →* Multiplicative (PrimeComplement p) :=
      πV.comp (eWV.toMonoidHom.comp eK₀W.toMonoidHom)
    have hπ₀_cont : Continuous π₀ :=
      hπV_cont.comp (eWV.continuous.comp eK₀W.continuous)
    have hπ₀_surj : Function.Surjective π₀ :=
      hπV_surj.comp (eWV.surjective.comp eK₀W.surjective)
    have : Normal (↥K₀) ↥L₀ := hL₀_gal.to_normal
    let resL₀ : (Ω ≃ₐ[↥K₀] Ω) →* (↥L₀ ≃ₐ[↥K₀] ↥L₀) := AlgEquiv.restrictNormalHom L₀
    have hresL₀_surj : Function.Surjective resL₀ := AlgEquiv.restrictNormalHom_surjective Ω
    have hresL₀_cont : Continuous resL₀ := restrictNormalHom_continuous L₀
    have hker_eq : resL₀.ker = π₀.ker := by
      ext σ
      rw [L₀.restrictNormalHom_ker, MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
      change (∀ y ∈ L₀, σ y = y) ↔ πV ⟨ψZ (eK₀W σ).1, (eK₀W σ).2⟩ = 1
      rw [hπV_ker]
      constructor
      · intro hfix
        refine ⟨(eK₀W σ).1, ?_, rfl⟩
        change (eK₀W σ).1 ∈ Lf.fixingSubgroup
        rw [IntermediateField.mem_fixingSubgroup_iff]
        rintro _ ⟨x, rfl⟩
        change (eK₀W σ).1 (algebraMap L Ω x) = algebraMap L Ω x
        exact hfix (algebraMap L Ω x) ⟨x, rfl⟩
      · rintro ⟨τ, hτ, hτσ⟩
        have heq_στ : τ = (eK₀W σ).1 := ψZ.injective hτσ
        change τ ∈ Lf.fixingSubgroup at hτ
        rw [heq_στ, IntermediateField.mem_fixingSubgroup_iff] at hτ
        rintro _ ⟨x, rfl⟩
        change σ (algebraMap L Ω x) = algebraMap L Ω x
        exact hτ (algebraMap L Ω x) ⟨x, rfl⟩
    let qRes : (Ω ≃ₐ[↥K₀] Ω) ⧸ resL₀.ker ≃* (↥L₀ ≃ₐ[↥K₀] ↥L₀) :=
      QuotientGroup.quotientKerEquivOfSurjective resL₀ hresL₀_surj
    let qPi : (Ω ≃ₐ[↥K₀] Ω) ⧸ resL₀.ker →* Multiplicative (PrimeComplement p) :=
      QuotientGroup.lift resL₀.ker π₀ fun σ hσ => MonoidHom.mem_ker.mp (hker_eq ▸ hσ)
    have hqPi_bij : Function.Bijective qPi := by
      refine ⟨fun a b hab => ?_, fun y => ?_⟩
      · rcases QuotientGroup.mk_surjective a with ⟨σ, rfl⟩
        rcases QuotientGroup.mk_surjective b with ⟨τ, rfl⟩
        rw [QuotientGroup.eq]
        have h1 : π₀ (σ⁻¹ * τ) = 1 := by
          change qPi (QuotientGroup.mk' resL₀.ker (σ⁻¹ * τ)) = 1
          rw [map_mul, map_inv, map_mul, map_inv]
          change (qPi (QuotientGroup.mk σ))⁻¹ * qPi (QuotientGroup.mk τ) = 1
          rw [hab, inv_mul_cancel]
        exact hker_eq.symm ▸ MonoidHom.mem_ker.mpr h1
      · rcases hπ₀_surj y with ⟨σ, rfl⟩
        exact ⟨QuotientGroup.mk σ, rfl⟩
    have hqPi_cont : Continuous qPi := hπ₀_cont.quotient_lift _
    have hqRes_cont : Continuous qRes.toMonoidHom := hresL₀_cont.quotient_lift _
    have : CompactSpace ((Ω ≃ₐ[↥K₀] Ω) ⧸ resL₀.ker) := Quotient.compactSpace
    have : T2Space (↥L₀ ≃ₐ[↥K₀] ↥L₀) := gal_t2Space (↥K₀) ↥L₀
    let eQPi : ((Ω ≃ₐ[↥K₀] Ω) ⧸ resL₀.ker) ≃ₜ* Multiplicative (PrimeComplement p) :=
      have : T2Space (Multiplicative (PrimeComplement p)) :=
        inferInstanceAs (T2Space (PrimeComplement p))
      continuousMulEquivOfBijective qPi hqPi_bij hqPi_cont
    let eQRes : ((Ω ≃ₐ[↥K₀] Ω) ⧸ resL₀.ker) ≃ₜ* (↥L₀ ≃ₐ[↥K₀] ↥L₀) :=
      continuousMulEquivOfBijective qRes.toMonoidHom qRes.bijective hqRes_cont
    let eGalL : (L ≃ₐ[↥K₀] L) ≃ₜ* Multiplicative (PrimeComplement p) :=
      ((krullConjEquiv eLL₀).trans eQRes.symm).trans eQPi
    exact ⟨K₀, hK₀_perf, hK₀L_gal, ⟨eGalL⟩, fun σ τ _ => hG₀_comm σ τ⟩
  · rintro ⟨K₀, hperf, hgal, ⟨ψC⟩, hcent⟩
    have : PerfectField (↥K₀) := hperf
    have : IsGalois (↥K₀) L := hgal
    have halg₀ : Algebra.IsAlgebraic (↥K₀) L := inferInstance
    have : IsAlgClosure (↥K₀) Ω := isAlgClosure_of_subfield K₀ halg₀
    have : Algebra.IsAlgebraic (↥K₀) Ω := IsAlgClosure.isAlgebraic
    have : IsGalois (↥K₀) Ω := isGalois_of_perfect_closure (↥K₀) Ω
    have : T2Space (Ω ≃ₐ[↥K₀] Ω) := gal_t2Space (↥K₀) Ω
    let L₀ : IntermediateField (↥K₀) Ω := (IsScalarTower.toAlgHom (↥K₀) L Ω).fieldRange
    let eLL₀ : L ≃ₐ[↥K₀] ↥L₀ :=
      AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom (↥K₀) L Ω)
    have hL₀_gal : IsGalois (↥K₀) ↥L₀ := IsGalois.of_algEquiv eLL₀
    have : Normal (↥K₀) ↥L₀ := hL₀_gal.to_normal
    let π : (Ω ≃ₐ[↥K₀] Ω) →* Multiplicative (PrimeComplement p) :=
      ψC.toMonoidHom.comp
        ((krullConjEquiv eLL₀.symm).toMonoidHom.comp (AlgEquiv.restrictNormalHom L₀))
    have hπ_cont : Continuous π :=
      ψC.continuous.comp ((krullConjEquiv eLL₀.symm).continuous.comp
        (restrictNormalHom_continuous L₀))
    have hπ_surj : Function.Surjective π :=
      ψC.surjective.comp ((krullConjEquiv eLL₀.symm).surjective.comp
        (AlgEquiv.restrictNormalHom_surjective Ω))
    have hπ_ker : π.ker = L₀.fixingSubgroup := by
      ext σ
      rw [← L₀.restrictNormalHom_ker, MonoidHom.mem_ker, MonoidHom.mem_ker]
      change ψC (krullConjEquiv eLL₀.symm (AlgEquiv.restrictNormalHom L₀ σ)) = 1 ↔
        AlgEquiv.restrictNormalHom L₀ σ = 1
      refine ⟨fun h => ?_, fun h => by rw [h, map_one, map_one]⟩
      apply (krullConjEquiv eLL₀.symm).injective
      rw [map_one]
      exact ψC.injective (h.trans (map_one ψC).symm)
    have hH_cent : ∀ h ∈ L₀.fixingSubgroup, ∀ g : Ω ≃ₐ[↥K₀] Ω, h * g = g * h := by
      intro h hh g
      rw [IntermediateField.mem_fixingSubgroup_iff] at hh
      exact hcent h g fun x => hh (algebraMap L Ω x) ⟨x, rfl⟩
    have hH_iso : Nonempty (↥L₀.fixingSubgroup ≃ₜ* Multiplicative (PadicInt p)) :=
      ⟨(galTowerTopEquiv (↥K₀) L Ω).symm.trans φL⟩
    rcases central_profinite_extension_iso_zhat p (Ω ≃ₐ[↥K₀] Ω)
      (gal_nhds_one_open_normal_basis (↥K₀) Ω) L₀.fixingSubgroup hH_cent hH_iso
      π hπ_cont hπ_surj hπ_ker with ⟨φZ⟩
    exact ⟨K₀, halg₀, ⟨(absGaloisGroupEquiv (↥K₀) Ω).trans φZ⟩⟩

/-- Strict sequence of primes away from `p`, embedding `ℕ → Bool` into `PrimeComplement p`. -/
private def primeSeqAway (p : ℕ) : ℕ → ℕ
  | 0 => Nat.minFac ((p + 1).factorial + 1)
  | n + 1 => Nat.minFac ((primeSeqAway p n + 1).factorial + 1)

private lemma primeSeqAway_spec (p : ℕ) :
    (∀ n : ℕ, (primeSeqAway p n).Prime ∧ primeSeqAway p n ≠ p) ∧
    StrictMono (primeSeqAway p) := by
  have hstep : ∀ m : ℕ, (Nat.minFac ((m + 1).factorial + 1)).Prime ∧
      m < Nat.minFac ((m + 1).factorial + 1) := by
    intro m
    have hpos : 0 < (m + 1).factorial := Nat.factorial_pos (m + 1)
    have hne1 : (m + 1).factorial + 1 ≠ 1 := by omega
    have hpr : (Nat.minFac ((m + 1).factorial + 1)).Prime := Nat.minFac_prime hne1
    refine ⟨hpr, ?_⟩
    by_contra hle
    have hle' : Nat.minFac ((m + 1).factorial + 1) ≤ m + 1 := by omega
    have hd1 : Nat.minFac ((m + 1).factorial + 1) ∣ (m + 1).factorial :=
      Nat.dvd_factorial hpr.pos hle'
    have hd2 : Nat.minFac ((m + 1).factorial + 1) ∣ (m + 1).factorial + 1 :=
      Nat.minFac_dvd _
    have hd3 : Nat.minFac ((m + 1).factorial + 1) ∣ 1 := (Nat.dvd_add_right hd1).mp hd2
    exact hpr.not_dvd_one hd3
  have hgt : ∀ n : ℕ, p < primeSeqAway p n := by
    intro n
    induction n with
    | zero => exact (hstep p).2
    | succ n ih => exact lt_trans ih (hstep (primeSeqAway p n)).2
  have hpr : ∀ n : ℕ, (primeSeqAway p n).Prime := by
    intro n
    cases n with
    | zero => exact (hstep p).1
    | succ n => exact (hstep (primeSeqAway p n)).1
  refine ⟨fun n => ⟨hpr n, (hgt n).ne'⟩, strictMono_nat_of_lt_succ fun n => (hstep _).2⟩

/-- Automorphism and cardinality obstruction to quasi-finite descent: if a perfect field `L` with
`HasZpAbsoluteGaloisGroup p L` contains an algebraic quasi-finite subfield, then
`Multiplicative (PrimeComplement p)` embeds as a subgroup of the ring automorphism group `L ≃+* L`,
`L ≃+* L` has at least continuum cardinality `(ℕ → Bool) ↪ (L ≃+* L)`, and `L` is not
automorphism-rigid. -/
theorem quasiFiniteDescent_automorphism_obstruction (p : ℕ) [Fact p.Prime]
    (L : Type) [Field L] [PerfectField L] (hL : HasZpAbsoluteGaloisGroup p L)
    (hdesc : AdmitsAlgebraicQuasiFiniteSubfield L) :
    (∃ ι : Multiplicative (PrimeComplement p) →* (L ≃+* L), Function.Injective ι) ∧
    (∃ f : (ℕ → Bool) → (L ≃+* L), Function.Injective f) ∧
    ¬ IsAutomorphismRigid L := by
  classical
  rcases (admitsAlgebraicQuasiFiniteSubfield_iff p L hL).mp hdesc with
    ⟨K₀, _, _, ⟨ψC⟩, _⟩
  let toRing : (L ≃ₐ[↥K₀] L) →* (L ≃+* L) :=
    { toFun := fun σ => σ.toRingEquiv
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have htoRing_inj : Function.Injective toRing := fun σ₁ σ₂ h =>
    AlgEquiv.ext fun x => RingEquiv.congr_fun h x
  let ι : Multiplicative (PrimeComplement p) →* (L ≃+* L) :=
    toRing.comp ψC.symm.toMonoidHom
  have hι_inj : Function.Injective ι := htoRing_inj.comp ψC.symm.injective
  rcases primeSeqAway_spec p with ⟨hpr, hmono⟩
  let emb : (ℕ → Bool) → Multiplicative (PrimeComplement p) := fun ε =>
    Multiplicative.ofAdd fun q =>
      if ∃ n : ℕ, primeSeqAway p n = q.1 ∧ ε n = true then 1 else 0
  have hemb_inj : Function.Injective emb := by
    intro ε₁ ε₂ heq
    funext n
    let qn : {q : ℕ // Nat.Prime q ∧ q ≠ p} := ⟨primeSeqAway p n, hpr n⟩
    have hc := congrFun (congrArg Multiplicative.toAdd heq) qn
    simp only [emb, toAdd_ofAdd] at hc
    have hiff : ∀ ε : ℕ → Bool,
        (∃ m : ℕ, primeSeqAway p m = qn.1 ∧ ε m = true) ↔ ε n = true := by
      intro ε
      refine ⟨fun ⟨m, hm, hε⟩ => ?_, fun hε => ⟨n, rfl, hε⟩⟩
      have hmn : m = n := hmono.injective hm
      rwa [← hmn]
    cases h1 : ε₁ n <;> cases h2 : ε₂ n
    · rfl
    · simp only [hiff, h1, h2, Bool.false_eq_true, ↓reduceIte] at hc
      exact False.elim (one_ne_zero hc.symm)
    · simp only [hiff, h1, h2, Bool.false_eq_true, ↓reduceIte] at hc
      exact False.elim (one_ne_zero hc)
    · rfl
  have hnot_rigid : ¬ IsAutomorphismRigid L := by
    intro hrig
    let ε₀ : ℕ → Bool := fun _ => false
    let ε₁ : ℕ → Bool := fun _ => true
    have hne : ε₀ ≠ ε₁ := fun h => Bool.false_ne_true (congrFun h 0)
    have heq : ι (emb ε₀) = ι (emb ε₁) := (hrig _).trans (hrig _).symm
    exact hne (hemb_inj (hι_inj heq))
  exact ⟨⟨ι, hι_inj⟩, ⟨ι ∘ emb, hι_inj.comp hemb_inj⟩, hnot_rigid⟩

/-- Downward-closure and structural properties of `ProcyclicDescentSpectrum L` for every perfect
field `L` with `HasZpAbsoluteGaloisGroup p L`: `{p}` belongs to the spectrum, every set `S` in the
spectrum contains `p`, the spectrum is downward-closed among prime sets containing `p`, and
`AdmitsAlgebraicQuasiFiniteSubfield L` holds if and only if the set of all primes belongs to the
spectrum. -/
theorem procyclicDescentSpectrum_downward_closed (p : ℕ) [hp : Fact p.Prime]
    (L : Type) [Field L] [PerfectField L] (hL : HasZpAbsoluteGaloisGroup p L) :
    ({p} : Set ℕ) ∈ ProcyclicDescentSpectrum L ∧
    (∀ S ∈ ProcyclicDescentSpectrum L, p ∈ S) ∧
    (∀ S T : Set ℕ, S ∈ ProcyclicDescentSpectrum L → T ⊆ S → p ∈ T →
      T ∈ ProcyclicDescentSpectrum L) ∧
    (AdmitsAlgebraicQuasiFiniteSubfield L ↔ {q : ℕ | q.Prime} ∈ ProcyclicDescentSpectrum L) := by
  classical
  rcases hL with ⟨φL⟩
  set Ω := AlgebraicClosure L
  -- (1) `{p} ∈ ProcyclicDescentSpectrum L` witnessed by `K = ⊤`.
  have htop_mem : ({p} : Set ℕ) ∈ ProcyclicDescentSpectrum L := by
    have htop_alg : Algebra.IsAlgebraic ↥(⊤ : Subfield L) L :=
      ⟨fun x => ⟨Polynomial.X - Polynomial.C ⟨x, Subfield.mem_top x⟩,
        Polynomial.X_sub_C_ne_zero _, by
          simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
          exact sub_self x⟩⟩
    refine ⟨fun q hq => hq.symm ▸ hp.out, ⊤, htop_alg, ?_⟩
    have : Algebra.IsAlgebraic ↥(⊤ : Subfield L) L := htop_alg
    have : IsAlgClosure ↥(⊤ : Subfield L) Ω := isAlgClosure_of_subfield ⊤ htop_alg
    have : Algebra.IsAlgebraic ↥(⊤ : Subfield L) Ω := IsAlgClosure.isAlgebraic
    have : PerfectField ↥(⊤ : Subfield L) :=
      perfectField_of_fixed_subfield (Ω := Ω) ∅ ⊤ fun _ => by simp
    have : IsGalois ↥(⊤ : Subfield L) Ω := isGalois_of_perfect_closure ↥(⊤ : Subfield L) Ω
    let eTopGal : (Ω ≃ₐ[↥(⊤ : Subfield L)] Ω) ≃ₜ* (Ω ≃ₐ[L] Ω) :=
      let fwd : (Ω ≃ₐ[L] Ω) →* (Ω ≃ₐ[↥(⊤ : Subfield L)] Ω) :=
        { toFun := fun σ => { σ.toRingEquiv with commutes' := fun c => σ.commutes c.1 }
          map_one' := AlgEquiv.ext fun _ => rfl
          map_mul' := fun _ _ => AlgEquiv.ext fun _ => rfl }
      have hbij : Function.Bijective fwd :=
        ⟨fun _ _ h => AlgEquiv.ext fun y => AlgEquiv.congr_fun h y,
          fun τ =>
            ⟨{ τ.toRingEquiv with commutes' := fun x => τ.commutes ⟨x, Subfield.mem_top x⟩ },
              AlgEquiv.ext fun _ => rfl⟩⟩
      have hcont : Continuous fwd := galRestrictScalars_continuous ↥(⊤ : Subfield L) L Ω
      have : T2Space (Ω ≃ₐ[↥(⊤ : Subfield L)] Ω) := gal_t2Space ↥(⊤ : Subfield L) Ω
      (continuousMulEquivOfBijective fwd hbij hcont).symm
    let eSingle : Multiplicative (PadicInt p) ≃ₜ*
        Multiplicative (ProcyclicProduct ({p} : Set ℕ)) :=
      { toFun := fun x => Multiplicative.ofAdd fun r =>
          padicCast (Set.mem_singleton_iff.mp r.2.2).symm (Multiplicative.toAdd x)
        invFun := fun y => Multiplicative.ofAdd (Multiplicative.toAdd y ⟨p, hp.out, rfl⟩)
        left_inv := fun _ => rfl
        right_inv := fun y => by
          apply Multiplicative.toAdd.injective
          funext ⟨r, _, hrp⟩
          cases hrp
          rfl
        map_mul' := fun _ _ => by
          apply Multiplicative.toAdd.injective
          funext ⟨r, _, hrp⟩
          cases hrp
          rfl
        continuous_toFun := continuous_ofAdd.comp
          (continuous_pi fun ⟨r, _, hrp⟩ => by
            cases hrp
            exact continuous_toAdd)
        continuous_invFun := continuous_ofAdd.comp
          (continuous_mult_coord
            (f := fun r : {r : ℕ // Nat.Prime r ∧ r ∈ ({p} : Set ℕ)} => r.1)
            ⟨p, hp.out, rfl⟩) }
    exact ⟨(((absGaloisGroupEquiv ↥(⊤ : Subfield L) Ω).trans eTopGal).trans φL).trans eSingle⟩
  -- (2) Every `S ∈ ProcyclicDescentSpectrum L` contains `p`.
  have hp_mem : ∀ S ∈ ProcyclicDescentSpectrum L, p ∈ S := by
    rintro S ⟨_, K, halg, ⟨φS⟩⟩
    by_contra hpS
    have : Algebra.IsAlgebraic (↥K) L := halg
    have : IsAlgClosure (↥K) Ω := isAlgClosure_of_subfield K halg
    have : Algebra.IsAlgebraic (↥K) Ω := IsAlgClosure.isAlgebraic
    let φKΩ : (Ω ≃ₐ[↥K] Ω) ≃ₜ* Multiplicative (ProcyclicProduct S) :=
      (absGaloisGroupEquiv (↥K) Ω).symm.trans φS
    let eHL : (Ω ≃ₐ[L] Ω) ≃ₜ* ↥((IsScalarTower.toAlgHom (↥K) L Ω).fieldRange.fixingSubgroup) :=
      galTowerTopEquiv (↥K) L Ω
    let emb : Multiplicative (PadicInt p) →* Multiplicative (ProcyclicProduct S) :=
      φKΩ.toMonoidHom.comp
        (((IsScalarTower.toAlgHom (↥K) L Ω).fieldRange.fixingSubgroup.subtype).comp
          (eHL.toMonoidHom.comp φL.symm.toMonoidHom))
    have hemb_cont : Continuous emb :=
      φKΩ.continuous.comp (continuous_subtype_val.comp (eHL.continuous.comp φL.symm.continuous))
    have hemb_inj : Function.Injective emb :=
      φKΩ.injective.comp (Subtype.val_injective.comp (eHL.injective.comp φL.symm.injective))
    have h1 : emb (Multiplicative.ofAdd 1) = 1 := by
      apply Multiplicative.toAdd.injective
      funext r
      have hrp : r.1 ≠ p := fun h => hpS (h ▸ r.2.2)
      let πr : Multiplicative (ProcyclicProduct S) →* Multiplicative (PadicInt r.1) :=
        { toFun := fun g => Multiplicative.ofAdd (Multiplicative.toAdd g r)
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      exact congrArg Multiplicative.toAdd
        (continuous_mulHom_padicInt_eq_one_of_ne hrp (πr.comp emb)
          (continuous_ofAdd.comp ((continuous_mult_coord r).comp hemb_cont))
          (Multiplicative.ofAdd 1))
    have h01 := hemb_inj (h1.trans (map_one emb).symm)
    exact one_ne_zero (congrArg Multiplicative.toAdd h01)
  -- (3) Downward closure: if `S ∈ ProcyclicDescentSpectrum L`, `T ⊆ S`, `p ∈ T`, then `T ∈ ...`.
  have hdown : ∀ S T : Set ℕ, S ∈ ProcyclicDescentSpectrum L → T ⊆ S → p ∈ T →
      T ∈ ProcyclicDescentSpectrum L := by
    rintro S T ⟨hSpr, K, halg, ⟨φS⟩⟩ hTS hpT
    refine ⟨fun q hq => hSpr q (hTS hq), ?_⟩
    have : Algebra.IsAlgebraic (↥K) L := halg
    have : IsAlgClosure (↥K) Ω := isAlgClosure_of_subfield K halg
    have : Algebra.IsAlgebraic (↥K) Ω := IsAlgClosure.isAlgebraic
    let φKΩ : (Ω ≃ₐ[↥K] Ω) ≃ₜ* Multiplicative (ProcyclicProduct S) :=
      (absGaloisGroupEquiv (↥K) Ω).symm.trans φS
    -- Closed subgroup V_T = {g ∈ ProcyclicProduct S | ∀ q ∉ T, g_q = 0} ≃ₜ* ProcyclicProduct T.
    let VT : Subgroup (Multiplicative (ProcyclicProduct S)) :=
      { carrier := {g | ∀ q : {q : ℕ // Nat.Prime q ∧ q ∈ S}, q.1 ∉ T →
          Multiplicative.toAdd g q = 0}
        one_mem' := fun _ _ => rfl
        mul_mem' := fun {a b} ha hb q hq => by
          change Multiplicative.toAdd a q + Multiplicative.toAdd b q = 0
          rw [ha q hq, hb q hq, add_zero]
        inv_mem' := fun {a} ha q hq => by
          change -Multiplicative.toAdd a q = 0
          rw [ha q hq, neg_zero] }
    have hVT_closed : IsClosed (VT : Set (Multiplicative (ProcyclicProduct S))) := by
      have heq : (VT : Set (Multiplicative (ProcyclicProduct S))) =
          ⋂ (q : {q : ℕ // Nat.Prime q ∧ q ∈ S}) (_ : q.1 ∉ T),
            (fun g : Multiplicative (ProcyclicProduct S) => Multiplicative.toAdd g q) ⁻¹' {0} := by
        ext g
        simp [VT]
      rw [heq]
      exact isClosed_iInter fun q => isClosed_iInter fun _ =>
        isClosed_singleton.preimage (continuous_mult_coord q)
    let eVT : ↥VT ≃ₜ* Multiplicative (ProcyclicProduct T) :=
      { toFun := fun g => Multiplicative.ofAdd fun r =>
          Multiplicative.toAdd g.1 ⟨r.1, r.2.1, hTS r.2.2⟩
        invFun := fun y =>
          ⟨Multiplicative.ofAdd fun q =>
            if hqT : q.1 ∈ T then Multiplicative.toAdd y ⟨q.1, q.2.1, hqT⟩ else 0,
            fun q hqT => dif_neg hqT⟩
        left_inv := fun g => by
          apply Subtype.ext
          apply Multiplicative.toAdd.injective
          funext q
          by_cases hqT : q.1 ∈ T
          · exact dif_pos hqT
          · exact (dif_neg hqT).trans (g.2 q hqT).symm
        right_inv := fun y => by
          apply Multiplicative.toAdd.injective
          funext r
          exact dif_pos r.2.2
        map_mul' := fun _ _ => rfl
        continuous_toFun := continuous_ofAdd.comp (continuous_pi fun r =>
          (continuous_mult_coord (f := fun q : {q : ℕ // q.Prime ∧ q ∈ S} => q.1)
            ⟨r.1, r.2.1, hTS r.2.2⟩).comp continuous_subtype_val)
        continuous_invFun := Continuous.subtype_mk
          (continuous_ofAdd.comp (continuous_pi fun q => by
            by_cases hqT : q.1 ∈ T
            · have heq : (fun y : Multiplicative (ProcyclicProduct T) =>
                  if h : q.1 ∈ T then
                    (Multiplicative.toAdd y : ProcyclicProduct T) ⟨q.1, q.2.1, h⟩
                  else 0) =
                fun y : Multiplicative (ProcyclicProduct T) =>
                  (Multiplicative.toAdd y : ProcyclicProduct T) ⟨q.1, q.2.1, hqT⟩ :=
                funext fun _ => dif_pos hqT
              rw [heq]
              exact continuous_mult_coord (f := fun r : {r : ℕ // r.Prime ∧ r ∈ T} => r.1)
                ⟨q.1, q.2.1, hqT⟩
            · have heq : (fun y : Multiplicative (ProcyclicProduct T) =>
                  if h : q.1 ∈ T then
                    (Multiplicative.toAdd y : ProcyclicProduct T) ⟨q.1, q.2.1, h⟩
                  else 0) =
                fun _ => (0 : PadicInt q.1) := funext fun _ => dif_neg hqT
              rw [heq]
              exact continuous_const)) _ }
    -- Pass through inseparable closure K_ins ≤ L and take fixed field K_T = L^{φKΩ⁻¹(V_T)}.
    let WT : Subgroup (Ω ≃ₐ[↥K] Ω) := VT.comap φKΩ.toMonoidHom
    have hWT_closed : IsClosed (WT : Set (Ω ≃ₐ[↥K] Ω)) := hVT_closed.preimage φKΩ.continuous
    -- Gal(Ω/L) maps into WT since for q ∉ T we have q ≠ p.
    have hL_in_WT : (IsScalarTower.toAlgHom (↥K) L Ω).fieldRange.fixingSubgroup ≤ WT := by
      let eHL := galTowerTopEquiv (↥K) L Ω
      let emb : Multiplicative (PadicInt p) →* Multiplicative (ProcyclicProduct S) :=
        φKΩ.toMonoidHom.comp
          (((IsScalarTower.toAlgHom (↥K) L Ω).fieldRange.fixingSubgroup.subtype).comp
            (eHL.toMonoidHom.comp φL.symm.toMonoidHom))
      have hemb_cont : Continuous emb :=
        φKΩ.continuous.comp (continuous_subtype_val.comp (eHL.continuous.comp φL.symm.continuous))
      intro σ hσ q hqT
      have hqp : q.1 ≠ p := fun h => hqT (h ▸ hpT)
      let x : Multiplicative (PadicInt p) := φL (eHL.symm ⟨σ, hσ⟩)
      have hσx : φKΩ.toMonoidHom σ = emb x := by
        have h1 : φL.symm x = eHL.symm ⟨σ, hσ⟩ := φL.symm_apply_apply (eHL.symm ⟨σ, hσ⟩)
        have h2 : eHL (φL.symm x) = ⟨σ, hσ⟩ := h1.symm ▸ eHL.apply_symm_apply ⟨σ, hσ⟩
        change φKΩ σ = φKΩ (eHL (φL.symm x)).1
        rw [h2]
      change Multiplicative.toAdd (φKΩ.toMonoidHom σ) q = 0
      rw [hσx]
      let πq : Multiplicative (ProcyclicProduct S) →* Multiplicative (PadicInt q.1) :=
        { toFun := fun g => Multiplicative.ofAdd (Multiplicative.toAdd g q)
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      exact congrArg Multiplicative.toAdd
        (continuous_mulHom_padicInt_eq_one_of_ne hqp (πq.comp emb)
          (continuous_ofAdd.comp ((continuous_mult_coord q).comp hemb_cont)) x)
    let Kins : Subfield L :=
      { carrier := {x : L | ∀ σ : Ω ≃ₐ[↥K] Ω, σ (algebraMap L Ω x) = algebraMap L Ω x}
        zero_mem' := fun _ => by simp
        one_mem' := fun _ => by simp
        add_mem' := fun {a b} ha hb σ => by simp [map_add, ha σ, hb σ]
        neg_mem' := fun {a} ha σ => by simp [map_neg, ha σ]
        mul_mem' := fun {a b} ha hb σ => by simp [map_mul, ha σ, hb σ]
        inv_mem' := fun {a} ha σ => by simp [map_inv₀, ha σ] }
    have hKle : K ≤ Kins := fun x hx σ => σ.commutes ⟨x, hx⟩
    have : PerfectField (↥Kins) :=
      perfectField_of_fixed_subfield (Set.range fun σ : Ω ≃ₐ[↥K] Ω => σ.toRingEquiv.toRingHom)
        Kins fun x => ⟨fun hx _ ⟨σ, hσ⟩ => hσ ▸ hx σ, fun hx σ => hx _ ⟨σ, rfl⟩⟩
    have halg_ins : Algebra.IsAlgebraic (↥Kins) L := isAlgebraic_of_subfield_le hKle halg
    have : Algebra.IsAlgebraic (↥Kins) L := halg_ins
    have : IsAlgClosure (↥Kins) Ω := isAlgClosure_of_subfield Kins halg_ins
    have : Algebra.IsAlgebraic (↥Kins) Ω := IsAlgClosure.isAlgebraic
    have hKins_gal : IsGalois (↥Kins) Ω := isGalois_of_perfect_closure (↥Kins) Ω
    have : IsGalois (↥Kins) Ω := hKins_gal
    let eRes : (Ω ≃ₐ[↥Kins] Ω) ≃ₜ* (Ω ≃ₐ[↥K] Ω) :=
      @galSubfieldLeTopEquiv L Ω _ _ _ _ K Kins hKle halg hKins_gal fun σ x => x.2 σ
    let WT' : Subgroup (Ω ≃ₐ[↥Kins] Ω) := WT.comap eRes.toMonoidHom
    have hWT'_closed : IsClosed (WT' : Set (Ω ≃ₐ[↥Kins] Ω)) :=
      hWT_closed.preimage eRes.continuous
    let KT : Subfield L :=
      { carrier := {x : L | ∀ σ ∈ WT', σ (algebraMap L Ω x) = algebraMap L Ω x}
        zero_mem' := fun _ _ => by simp
        one_mem' := fun _ _ => by simp
        add_mem' := fun {a b} ha hb σ hσ => by simp [map_add, ha σ hσ, hb σ hσ]
        neg_mem' := fun {a} ha σ hσ => by simp [map_neg, ha σ hσ]
        mul_mem' := fun {a b} ha hb σ hσ => by simp [map_mul, ha σ hσ, hb σ hσ]
        inv_mem' := fun {a} ha σ hσ => by simp [map_inv₀, ha σ hσ] }
    have hKins_KT : Kins ≤ KT := fun x hx σ _ => σ.commutes ⟨x, hx⟩
    have : PerfectField (↥KT) :=
      perfectField_of_fixed_subfield
        (Set.range fun σ : ↥WT' => σ.1.toRingEquiv.toRingHom) KT fun x =>
          ⟨fun hx _ ⟨σ, hσ⟩ => hσ ▸ hx σ.1 σ.2, fun hx σ hσ => hx _ ⟨⟨σ, hσ⟩, rfl⟩⟩
    have halg_T : Algebra.IsAlgebraic (↥KT) L := isAlgebraic_of_subfield_le hKins_KT halg_ins
    have : Algebra.IsAlgebraic (↥KT) L := halg_T
    have : IsAlgClosure (↥KT) Ω := isAlgClosure_of_subfield KT halg_T
    have : Algebra.IsAlgebraic (↥KT) Ω := IsAlgClosure.isAlgebraic
    have hKT_gal : IsGalois (↥KT) Ω := isGalois_of_perfect_closure (↥KT) Ω
    have : IsGalois (↥KT) Ω := hKT_gal
    have hL_WT' : (IsScalarTower.toAlgHom (↥Kins) L Ω).fieldRange.fixingSubgroup ≤ WT' := by
      intro σ hσ
      refine hL_in_WT ?_
      rw [IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
      rintro _ ⟨y, rfl⟩
      change σ (algebraMap L Ω y) = algebraMap L Ω y
      exact hσ (algebraMap L Ω y) ⟨y, rfl⟩
    let eKT_WT' : (Ω ≃ₐ[↥KT] Ω) ≃ₜ* ↥WT' :=
      @galSubfieldFixedSubgroupEquiv L Ω _ _ _ _ Kins KT hKins_KT halg_ins hKins_gal hKT_gal
        WT' hWT'_closed hL_WT' fun _ => Iff.rfl
    have heWT_inv : ∀ v : ↥VT, eRes.symm (φKΩ.symm v.1) ∈ WT' := fun v => by
      change φKΩ (eRes (eRes.symm (φKΩ.symm v.1))) ∈ VT
      rw [eRes.apply_symm_apply, φKΩ.apply_symm_apply]
      exact v.2
    let eWT'_VT : ↥WT' ≃ₜ* ↥VT :=
      { toFun := fun w => ⟨φKΩ (eRes w.1), w.2⟩
        invFun := fun v => ⟨eRes.symm (φKΩ.symm v.1), heWT_inv v⟩
        left_inv := fun w => Subtype.ext (by simp)
        right_inv := fun v => Subtype.ext (by simp)
        map_mul' := fun _ _ => Subtype.ext (by simp)
        continuous_toFun :=
          Continuous.subtype_mk
            (φKΩ.continuous.comp (eRes.continuous.comp continuous_subtype_val)) fun w => w.2
        continuous_invFun := Continuous.subtype_mk
          (eRes.symm.continuous.comp (φKΩ.symm.continuous.comp continuous_subtype_val))
          heWT_inv }
    exact ⟨KT, halg_T,
      ⟨(((absGaloisGroupEquiv (↥KT) Ω).trans eKT_WT').trans eWT'_VT).trans eVT⟩⟩
  -- (4) Equivalence with `{q | q.Prime} ∈ ProcyclicDescentSpectrum L`.
  let eAll : Multiplicative ZHat ≃ₜ* Multiplicative (ProcyclicProduct {q : ℕ | q.Prime}) :=
    { toFun := fun g => Multiplicative.ofAdd fun r => Multiplicative.toAdd g ⟨r.1, r.2.1⟩
      invFun := fun h => Multiplicative.ofAdd fun q => Multiplicative.toAdd h ⟨q.1, q.2, q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_ofAdd.comp (continuous_pi fun r =>
        continuous_mult_coord (f := Subtype.val) ⟨r.1, r.2.1⟩)
      continuous_invFun := continuous_ofAdd.comp (continuous_pi fun q =>
        continuous_mult_coord
          (f := fun r : {r : ℕ // r.Prime ∧ r ∈ {s : ℕ | s.Prime}} => r.1)
          ⟨q.1, q.2, q.2⟩) }
  refine ⟨htop_mem, hp_mem, hdown, ⟨?_, ?_⟩⟩
  · rintro ⟨K, halg, ⟨φK⟩⟩
    exact ⟨fun _ h => h, K, halg, ⟨φK.trans eAll⟩⟩
  · rintro ⟨_, K, halg, ⟨φK⟩⟩
    exact ⟨K, halg, ⟨φK.trans eAll.symm⟩⟩

/-! ### Part III: Schur-Taylor prime selection and twisted regular Kummer wreath products -/

/-- Clear rational denominators of a polynomial `A : Polynomial ℚ` into a positive integer `d`
and an integer polynomial `B : Polynomial ℤ` with `B.map (Int.castRingHom ℚ) = C (d : ℚ) * A`. -/
private lemma rat_poly_clear_denom (A : Polynomial ℚ) :
    ∃ (d : ℕ) (B : Polynomial ℤ), 0 < d ∧
      B.map (Int.castRingHom ℚ) = Polynomial.C (d : ℚ) * A := by
  let d : ℕ := ∏ i ∈ A.support, (A.coeff i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ => (A.coeff i).pos
  have hd_dvd : ∀ i : ℕ, ((A.coeff i).den : ℤ) ∣ (d : ℤ) := by
    intro i
    by_cases hi : i ∈ A.support
    · exact Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ hi)
    · have h0 : A.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      simp [h0]
  let B : Polynomial ℤ :=
    ∑ i ∈ A.support,
      Polynomial.C ((A.coeff i).num * ((d : ℤ) / ((A.coeff i).den : ℤ))) * Polynomial.X ^ i
  refine ⟨d, B, hd_pos, ?_⟩
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  have hB_coeff : B.coeff i =
      if i ∈ A.support then (A.coeff i).num * ((d : ℤ) / ((A.coeff i).den : ℤ)) else 0 := by
    simp only [B, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  rw [hB_coeff]
  by_cases hi : i ∈ A.support
  · simp only [hi, ↓reduceIte]
    set q := A.coeff i
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hmul_int : ((d : ℤ) / (q.den : ℤ)) * (q.den : ℤ) = (d : ℤ) :=
      Int.ediv_mul_cancel (hd_dvd i)
    have hmul_rat : (((d : ℤ) / (q.den : ℤ) : ℤ) : ℚ) * (q.den : ℚ) = (d : ℚ) := by
      exact_mod_cast hmul_int
    apply mul_right_cancel₀ hden0
    calc (((q.num * ((d : ℤ) / (q.den : ℤ)) : ℤ) : ℚ)) * (q.den : ℚ)
        = (q.num : ℚ) * ((((d : ℤ) / (q.den : ℤ) : ℤ) : ℚ) * (q.den : ℚ)) := by
            push_cast; ring
      _ = (d : ℚ) * (q.num : ℚ) := by rw [hmul_rat]; ring
      _ = (d : ℚ) * (q * (q.den : ℚ)) := by rw [Rat.mul_den_eq_num]
      _ = (d : ℚ) * q * (q.den : ℚ) := by ring
  · have h0 : A.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
    simp [hi, h0]

/-- First-order Taylor congruence modulo `d ^ 2` for every integer polynomial `P`:
`d ^ 2 ∣ P.eval (n + d) - (P.eval n + d * P.derivative.eval n)`. -/
private lemma poly_int_taylor_mod_sq (P : Polynomial ℤ) (n d : ℤ) :
    d ^ 2 ∣ P.eval (n + d) - (P.eval n + d * P.derivative.eval n) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    simp only [Polynomial.eval_add, Polynomial.derivative_add]
    have heq : P₁.eval (n + d) + P₂.eval (n + d) -
          (P₁.eval n + P₂.eval n + d * (P₁.derivative.eval n + P₂.derivative.eval n)) =
        (P₁.eval (n + d) - (P₁.eval n + d * P₁.derivative.eval n)) +
        (P₂.eval (n + d) - (P₂.eval n + d * P₂.derivative.eval n)) := by ring
    rw [heq]
    exact dvd_add ih₁ ih₂
  | monomial k a =>
    have hpow : ∀ m : ℕ, d ^ 2 ∣ (n + d) ^ m - (n ^ m + (m : ℤ) * n ^ (m - 1) * d) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rcases m with _ | m
        · simp
        · rcases ih with ⟨u, hu⟩
          have hnd : (n + d) ^ (m + 1) = n ^ (m + 1) + ((m + 1 : ℕ) : ℤ) * n ^ m * d + d ^ 2 * u :=
            eq_add_of_sub_eq' hu
          refine ⟨n * u + u * d + ((m + 1 : ℕ) : ℤ) * n ^ m, ?_⟩
          rw [pow_succ (n + d) (m + 1), hnd]
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          ring
    rcases k with _ | k
    · simp
    · simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial,
        Nat.add_sub_cancel]
      rcases hpow (k + 1) with ⟨u, hu⟩
      simp only [Nat.add_sub_cancel] at hu
      refine ⟨a * u, ?_⟩
      have h1 : a * ((n + d) ^ (k + 1) - (n ^ (k + 1) + ((k + 1 : ℕ) : ℤ) * n ^ k * d)) =
          d ^ 2 * (a * u) := by rw [hu]; ring
      linarith

/-- Elementary Schur-Taylor prime-selection theorem: for every polynomial `P : Polynomial ℤ` of
positive degree with nonzero constant term that is separable over `ℚ`, and every nonzero `M : ℕ`,
there exist a prime `ℓ` and an integer `m₀` such that `¬ ℓ ∣ M`, `(ℓ : ℤ) ∣ P.eval m₀`, and
`¬ (ℓ : ℤ) ^ 2 ∣ P.eval m₀`. -/
theorem schur_taylor_exists_prime_val_one (P : Polynomial ℤ) (hdeg : 1 ≤ P.natDegree)
    (hP0 : P.eval 0 ≠ 0) (hsep : (P.map (Int.castRingHom ℚ)).Separable) {M : ℕ} (hM : M ≠ 0) :
    ∃ (ℓ : ℕ) (m₀ : ℤ), ℓ.Prime ∧ ¬ ℓ ∣ M ∧ (ℓ : ℤ) ∣ P.eval m₀ ∧
      ¬ (ℓ : ℤ) ^ 2 ∣ P.eval m₀ := by
  classical
  -- Step 1: Clear denominators in the Bézout identity witnessing separability of `P` over `ℚ`.
  rcases hsep with ⟨R₀, S₀, hbez₀⟩
  rw [Polynomial.derivative_map] at hbez₀
  rcases rat_poly_clear_denom R₀ with ⟨d₁, R₁, hd₁, hR₁⟩
  rcases rat_poly_clear_denom S₀ with ⟨d₂, S₁, hd₂, hS₁⟩
  let Δ : ℕ := d₁ * d₂
  have hΔ_pos : 0 < Δ := Nat.mul_pos hd₁ hd₂
  let R : Polynomial ℤ := Polynomial.C (d₂ : ℤ) * R₁
  let S : Polynomial ℤ := Polynomial.C (d₁ : ℤ) * S₁
  have hbez : R * P + S * P.derivative = Polynomial.C (Δ : ℤ) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    have hmapL : (R * P + S * P.derivative).map (Int.castRingHom ℚ) =
        Polynomial.C (d₂ : ℚ) * (Polynomial.C (d₁ : ℚ) * R₀) * P.map (Int.castRingHom ℚ) +
        Polynomial.C (d₁ : ℚ) * (Polynomial.C (d₂ : ℚ) * S₀) *
          P.derivative.map (Int.castRingHom ℚ) := by
      simp [R, S, hR₁, hS₁]
    have hmapR : (Polynomial.C (Δ : ℤ)).map (Int.castRingHom ℚ) =
        Polynomial.C ((d₁ : ℚ) * (d₂ : ℚ)) := by simp [Δ]
    rw [hmapL, hmapR]
    calc Polynomial.C (d₂ : ℚ) * (Polynomial.C (d₁ : ℚ) * R₀) * P.map (Int.castRingHom ℚ) +
          Polynomial.C (d₁ : ℚ) * (Polynomial.C (d₂ : ℚ) * S₀) *
            P.derivative.map (Int.castRingHom ℚ)
        = Polynomial.C ((d₁ : ℚ) * (d₂ : ℚ)) *
            (R₀ * P.map (Int.castRingHom ℚ) + S₀ * P.derivative.map (Int.castRingHom ℚ)) := by
            simp only [Polynomial.C_mul]; ring
      _ = Polynomial.C ((d₁ : ℚ) * (d₂ : ℚ)) := by rw [hbez₀, mul_one]
  -- Step 2: Schur substitution `P(a₀ * (2 M Δ) * t) = a₀ * Q(t)` with `Q(t) ≡ 1 (mod 2 M Δ)`.
  set a₀ : ℤ := P.eval 0
  have ha₀_coeff : P.coeff 0 = a₀ := Polynomial.coeff_zero_eq_eval_zero P
  let M' : ℕ := M * Δ
  have hM'_pos : 0 < M' := Nat.mul_pos (Nat.pos_of_ne_zero hM) hΔ_pos
  let B : ℤ := 2 * (M' : ℤ)
  have hB_ne : B ≠ 0 := by positivity
  let K : ℤ := a₀ * B
  have hK_ne : K ≠ 0 := mul_ne_zero hP0 hB_ne
  let Q : Polynomial ℤ :=
    1 + ∑ i ∈ Finset.Icc 1 P.natDegree,
      Polynomial.C (P.coeff i * B * K ^ (i - 1)) * Polynomial.X ^ i
  have hPQ_eval : ∀ t : ℤ, P.eval (K * t) = a₀ * Q.eval t := by
    intro t
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, ha₀_coeff, Q, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, mul_add, mul_one, Finset.mul_sum]
    rw [add_comm _ a₀]
    congr 1
    have hIcc : Finset.Icc 1 P.natDegree = (Finset.range P.natDegree).map
        ⟨fun j => j + 1, fun _ _ h => Nat.succ.inj h⟩ := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
      exact ⟨fun ⟨hm1, hm2⟩ => ⟨m - 1, by omega, by change m - 1 + 1 = m; omega⟩,
        fun ⟨j, hj, hjm⟩ => by change j + 1 = m at hjm; omega⟩
    rw [hIcc, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    change P.coeff (j + 1) * (K * t) ^ (j + 1) =
      a₀ * (P.coeff (j + 1) * B * K ^ (j + 1 - 1) * t ^ (j + 1))
    simp only [Nat.add_sub_cancel]
    calc P.coeff (j + 1) * (K * t) ^ (j + 1)
        = P.coeff (j + 1) * (K * K ^ j) * t ^ (j + 1) := by rw [mul_pow, pow_succ']; ring
      _ = a₀ * (P.coeff (j + 1) * B * K ^ j * t ^ (j + 1)) := by simp only [K]; ring
  have hQ_mod : ∀ t : ℤ, B ∣ Q.eval t - 1 := by
    intro t
    simp only [Q, Polynomial.eval_add, Polynomial.eval_one, add_sub_cancel_left,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    refine Finset.dvd_sum fun i _ => ?_
    exact ⟨P.coeff i * K ^ (i - 1) * t ^ i, by ring⟩
  have hQ_lead : Q.coeff P.natDegree ≠ 0 := by
    have h1 : (1 : Polynomial ℤ).coeff P.natDegree = 0 := by
      rw [Polynomial.coeff_one]
      have : P.natDegree ≠ 0 := by omega
      simp [this]
    simp only [Q, Polynomial.coeff_add, h1, zero_add, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single P.natDegree]
    · simp only [↓reduceIte]
      have hPne : P ≠ 0 := fun h => by simp [h] at hdeg
      have hlc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
      exact mul_ne_zero (mul_ne_zero hlc hB_ne) (pow_ne_zero _ hK_ne)
    · intro i _ hne
      exact if_neg hne.symm
    · intro hnot
      exact False.elim (hnot (Finset.mem_Icc.mpr ⟨hdeg, le_rfl⟩))
  have hQ_ne0 : Q ≠ 0 := fun h => hQ_lead (by simp [h])
  have hQm1_ne0 : Q - 1 ≠ 0 := fun h => hQ_lead (by
    have h1 : Q = 1 := sub_eq_zero.mp h
    rw [h1, Polynomial.coeff_one]
    exact if_neg (by omega))
  have hQp1_ne0 : Q + 1 ≠ 0 := fun h => hQ_lead (by
    have h1 : Q = -1 := eq_neg_of_add_eq_zero_left h
    rw [h1, Polynomial.coeff_neg, Polynomial.coeff_one, if_neg (by omega), neg_zero])
  let bad : Finset ℤ := Q.roots.toFinset ∪ (Q - 1).roots.toFinset ∪ (Q + 1).roots.toFinset
  have hex_t : ∃ t₀ : ℤ, t₀ ∉ bad := by
    let bound : ℕ := bad.sup Int.natAbs
    refine ⟨((bound + 1 : ℕ) : ℤ), fun hmem => ?_⟩
    have hle : (((bound + 1 : ℕ) : ℤ)).natAbs ≤ bound := Finset.le_sup (f := Int.natAbs) hmem
    rw [Int.natAbs_natCast] at hle
    omega
  rcases hex_t with ⟨t₀, ht₀⟩
  have hQt_ne0 : Q.eval t₀ ≠ 0 := fun h => ht₀ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne0).mpr h))))
  have hQt_ne1 : Q.eval t₀ ≠ 1 := fun h => ht₀ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQm1_ne0).mpr (by simp [h])))))
  have hQt_nem1 : Q.eval t₀ ≠ -1 := fun h => ht₀ (Finset.mem_union_right _
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQp1_ne0).mpr (by simp [h]))))
  have habs_gt1 : 1 < (Q.eval t₀).natAbs := by
    have hne0 : (Q.eval t₀).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hQt_ne0
    have hne1 : (Q.eval t₀).natAbs ≠ 1 := fun h1 => by
      rcases Int.natAbs_eq_natAbs_iff.mp (h1.trans (rfl : (1 : ℤ).natAbs = 1)) with h | h
      · exact hQt_ne1 h
      · exact hQt_nem1 h
    omega
  -- Step 3: Extract a prime divisor `ℓ ∣ Q(t₀)` (automatically coprime to `M * Δ`).
  let ℓ : ℕ := (Q.eval t₀).natAbs.minFac
  have hℓ_pr : ℓ.Prime := Nat.minFac_prime (by omega)
  have hℓ_dvd_Q : (ℓ : ℤ) ∣ Q.eval t₀ :=
    Int.natCast_dvd.mpr (Nat.minFac_dvd (Q.eval t₀).natAbs)
  have hℓ_ndvd_M' : ¬ ℓ ∣ M' := by
    intro hd
    have hℓ_B : (ℓ : ℤ) ∣ B :=
      dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd) 2
    have hℓ_sub : (ℓ : ℤ) ∣ Q.eval t₀ - 1 := dvd_trans hℓ_B (hQ_mod t₀)
    have hℓ_one : (ℓ : ℤ) ∣ 1 := by
      have := dvd_sub hℓ_dvd_Q hℓ_sub
      simpa using this
    exact hℓ_pr.not_dvd_one (Int.natCast_dvd_natCast.mp hℓ_one)
  have hℓ_ndvd_M : ¬ ℓ ∣ M := fun hd => hℓ_ndvd_M' (dvd_mul_of_dvd_left hd Δ)
  have hℓ_ndvd_Δ : ¬ ℓ ∣ Δ := fun hd => hℓ_ndvd_M' (dvd_mul_of_dvd_right hd M)
  let n₀ : ℤ := K * t₀
  have hℓ_Pn₀ : (ℓ : ℤ) ∣ P.eval n₀ := by
    change (ℓ : ℤ) ∣ P.eval (K * t₀)
    rw [hPQ_eval t₀]
    exact dvd_mul_of_dvd_right hℓ_dvd_Q a₀
  have hℓ_ndvd_deriv : ¬ (ℓ : ℤ) ∣ P.derivative.eval n₀ := by
    intro hd
    have hev := congrArg (Polynomial.eval n₀) hbez
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hev
    have hdΔ : (ℓ : ℤ) ∣ (Δ : ℤ) := by
      rw [← hev]
      exact dvd_add (dvd_mul_of_dvd_right hℓ_Pn₀ _) (dvd_mul_of_dvd_right hd _)
    exact hℓ_ndvd_Δ (Int.natCast_dvd_natCast.mp hdΔ)
  -- Step 4: Either `ℓ^2 ∤ P(n₀)` or Taylor shift `m₀ = n₀ + ℓ` achieves `v_ℓ(P(m₀)) = 1`.
  by_cases hsq : (ℓ : ℤ) ^ 2 ∣ P.eval n₀
  · refine ⟨ℓ, n₀ + (ℓ : ℤ), hℓ_pr, hℓ_ndvd_M, ?_, ?_⟩
    · have htay := poly_int_taylor_mod_sq P n₀ (ℓ : ℤ)
      have hℓ_sq : (ℓ : ℤ) ∣ (ℓ : ℤ) ^ 2 := dvd_pow_self (ℓ : ℤ) (by omega)
      have h1 : (ℓ : ℤ) ∣ P.eval (n₀ + (ℓ : ℤ)) -
          (P.eval n₀ + (ℓ : ℤ) * P.derivative.eval n₀) := dvd_trans hℓ_sq htay
      have h2 : (ℓ : ℤ) ∣ P.eval n₀ + (ℓ : ℤ) * P.derivative.eval n₀ :=
        dvd_add hℓ_Pn₀ (dvd_mul_right (ℓ : ℤ) _)
      simpa using dvd_add h1 h2
    · intro hsq'
      have htay := poly_int_taylor_mod_sq P n₀ (ℓ : ℤ)
      have h1 : (ℓ : ℤ) ^ 2 ∣ P.eval n₀ + (ℓ : ℤ) * P.derivative.eval n₀ := by
        have := dvd_sub hsq' htay
        simpa using this
      have h2 : (ℓ : ℤ) ^ 2 ∣ (ℓ : ℤ) * P.derivative.eval n₀ := by
        have := dvd_sub h1 hsq
        simpa using this
      rw [sq] at h2
      have hℓ0 : (ℓ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ_pr.ne_zero
      exact hℓ_ndvd_deriv ((mul_dvd_mul_iff_left hℓ0).mp h2)
  · exact ⟨ℓ, n₀, hℓ_pr, hℓ_ndvd_M, hℓ_Pn₀, hsq⟩

/-- Exact prime-ideal valuation factorization in the ring of integers `𝓞 K` of a number field `K`:
for every nonzero prime ideal `𝔏` and every nonzero ideal `I`, there exist `k : ℕ` and `J` with
`I = 𝔏 ^ k * J` and `¬ 𝔏 ∣ J`, and the exponent `k` is unique and additive under multiplication. -/
private lemma ringOfIntegers_prime_ideal_factor {K : Type*} [Field K] [NumberField K]
    (𝔏 : Ideal (NumberField.RingOfIntegers K)) (h𝔏0 : 𝔏 ≠ ⊥) [h𝔏p : 𝔏.IsPrime] :
    (∀ I : Ideal (NumberField.RingOfIntegers K), I ≠ ⊥ →
      ∃ (k : ℕ) (J : Ideal (NumberField.RingOfIntegers K)), I = 𝔏 ^ k * J ∧ ¬ 𝔏 ∣ J) ∧
    (∀ (k₁ k₂ : ℕ) (J₁ J₂ : Ideal (NumberField.RingOfIntegers K)),
      ¬ 𝔏 ∣ J₁ → ¬ 𝔏 ∣ J₂ → 𝔏 ^ k₁ * J₁ = 𝔏 ^ k₂ * J₂ → k₁ = k₂) := by
  have h𝔏_ne_top : 𝔏 ≠ ⊤ := h𝔏p.ne_top
  have h𝔏_norm_gt1 : 1 < Ideal.absNorm 𝔏 := by
    have hne0 : Ideal.absNorm 𝔏 ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp h𝔏0
    have hne1 : Ideal.absNorm 𝔏 ≠ 1 := fun h1 => h𝔏_ne_top (Ideal.absNorm_eq_one_iff.mp h1)
    omega
  have hex : ∀ (n : ℕ) (I : Ideal (NumberField.RingOfIntegers K)),
      I ≠ ⊥ → Ideal.absNorm I = n →
      ∃ (k : ℕ) (J : Ideal (NumberField.RingOfIntegers K)), I = 𝔏 ^ k * J ∧ ¬ 𝔏 ∣ J := by
    intro n
    refine Nat.strongRecOn n fun n ih I hI0 hn => ?_
    by_cases hd : 𝔏 ∣ I
    · rcases hd with ⟨I₁, hI₁⟩
      have hI₁0 : I₁ ≠ ⊥ := fun h => hI0 (by simp [hI₁, h])
      have hn1 : n = Ideal.absNorm 𝔏 * Ideal.absNorm I₁ := by
        rw [← hn, hI₁, map_mul]
      have hpos1 : 0 < Ideal.absNorm I₁ :=
        Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI₁0)
      have hlt : Ideal.absNorm I₁ < n := by
        rw [hn1]
        exact lt_mul_of_one_lt_left hpos1 h𝔏_norm_gt1
      rcases ih (Ideal.absNorm I₁) hlt I₁ hI₁0 rfl with ⟨k, J, hJ, hnd⟩
      refine ⟨k + 1, J, ?_, hnd⟩
      rw [hI₁, hJ, pow_succ', mul_assoc]
    · exact ⟨0, I, by simp, hd⟩
  refine ⟨fun I hI0 => hex (Ideal.absNorm I) I hI0 rfl, ?_⟩
  intro k₁ k₂ J₁ J₂ hnd₁ hnd₂ heq
  have hcancel : ∀ {a b : ℕ} {A B : Ideal (NumberField.RingOfIntegers K)},
      a < b → ¬ 𝔏 ∣ A → 𝔏 ^ a * A = 𝔏 ^ b * B → False := by
    intro a b A B hab hndA h
    have hpow0 : 𝔏 ^ a ≠ 0 := pow_ne_zero a h𝔏0
    have hsplit : 𝔏 ^ b * B = 𝔏 ^ a * (𝔏 * (𝔏 ^ (b - a - 1) * B)) := by
      rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add,
        show a + 1 + (b - a - 1) = b by omega]
    rw [hsplit] at h
    exact hndA ⟨𝔏 ^ (b - a - 1) * B, mul_left_cancel₀ hpow0 h⟩
  rcases lt_trichotomy k₁ k₂ with hlt | h | hgt
  · exact False.elim (hcancel hlt hnd₁ heq)
  · exact h
  · exact False.elim (hcancel hgt hnd₂ heq.symm)

/-- Dedekind prime-ideal multiplicity criterion for Kummer independence: if `𝔏` is a nonzero prime
ideal of `𝓞 K` (`K` a number field) dividing `span {x i₀}` strictly once (`¬ 𝔏 ^ 2 ∣ span {x i₀}`)
and not dividing `span {x i}` for any `i ≠ i₀`, then any relation
`a ^ p = b ^ p * ∏ i, (x i) ^ (c i)` with nonzero `a, b, x i ∈ 𝓞 K` and `0 < p` gives `p ∣ c i₀`. -/
private lemma ringOfIntegers_dvd_exp_of_kronecker_prime {K ι : Type*} [Field K] [NumberField K]
    [Fintype ι] {p : ℕ} (hp : 0 < p) (𝔏 : Ideal (NumberField.RingOfIntegers K))
    (h𝔏0 : 𝔏 ≠ ⊥) [h𝔏p : 𝔏.IsPrime] (x : ι → NumberField.RingOfIntegers K)
    (i₀ : ι) (hmem : x i₀ ∈ 𝔏)
    (hnsq : ¬ 𝔏 ^ 2 ∣ Ideal.span {x i₀}) (hother : ∀ i, i ≠ i₀ → x i ∉ 𝔏)
    {a b : NumberField.RingOfIntegers K} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (c : ι → ℕ)
    (hrel : a ^ p = b ^ p * ∏ i : ι, x i ^ c i) :
    p ∣ c i₀ := by
  classical
  have h𝔏_prime : Prime 𝔏 := Ideal.prime_of_isPrime h𝔏0 h𝔏p
  have hnd_mul : ∀ {A B : Ideal (NumberField.RingOfIntegers K)},
      ¬ 𝔏 ∣ A → ¬ 𝔏 ∣ B → ¬ 𝔏 ∣ A * B := fun hA hB hAB =>
    (h𝔏_prime.dvd_or_dvd hAB).elim hA hB
  have hnd_pow : ∀ {A : Ideal (NumberField.RingOfIntegers K)} (n : ℕ),
      ¬ 𝔏 ∣ A → ¬ 𝔏 ∣ A ^ n := by
    intro A n hA
    induction n with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, Ideal.dvd_iff_le, top_le_iff]
      exact h𝔏p.ne_top
    | succ n ih =>
      rw [pow_succ]
      exact hnd_mul ih hA
  rcases ringOfIntegers_prime_ideal_factor 𝔏 h𝔏0 with ⟨hfac, huniq⟩
  have hspan0 : ∀ r : NumberField.RingOfIntegers K, r ≠ 0 → Ideal.span {r} ≠ ⊥ :=
    fun r hr h => hr (Ideal.span_singleton_eq_bot.mp h)
  rcases hfac (Ideal.span {a}) (hspan0 a ha0) with ⟨ka, Ja, hJa, hndJa⟩
  rcases hfac (Ideal.span {b}) (hspan0 b hb0) with ⟨kb, Jb, hJb, hndJb⟩
  have hdvd_i₀ : 𝔏 ∣ Ideal.span {x i₀} :=
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
  rcases hdvd_i₀ with ⟨Ji₀, hJi₀⟩
  have hndJi₀ : ¬ 𝔏 ∣ Ji₀ := by
    rintro ⟨J', rfl⟩
    exact hnsq ⟨J', by rw [hJi₀, sq, mul_assoc]⟩
  let Jrest : Ideal (NumberField.RingOfIntegers K) :=
    ∏ i ∈ Finset.univ.erase i₀, (Ideal.span {x i}) ^ c i
  have hndJrest : ¬ 𝔏 ∣ Jrest := by
    have haux : ∀ s : Finset ι, (∀ i ∈ s, i ≠ i₀) →
        ¬ 𝔏 ∣ ∏ i ∈ s, (Ideal.span {x i}) ^ c i := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.prod_empty, Ideal.one_eq_top, Ideal.dvd_iff_le, top_le_iff]
        exact h𝔏p.ne_top
      | insert j s hj ih =>
        intro hs
        rw [Finset.prod_insert hj]
        refine hnd_mul (hnd_pow (c j) fun hd => ?_)
          (ih fun i hi => hs i (Finset.mem_insert_of_mem hi))
        exact hother j (hs j (Finset.mem_insert_self j s))
          ((Ideal.dvd_iff_le.mp hd) (Ideal.mem_span_singleton_self _))
    exact haux (Finset.univ.erase i₀) fun i hi => (Finset.mem_erase.mp hi).1
  have hspan_prod : ∀ s : Finset ι,
      Ideal.span {∏ i ∈ s, x i ^ c i} = ∏ i ∈ s, (Ideal.span {x i}) ^ c i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Ideal.one_eq_top]
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, ← Ideal.span_singleton_mul_span_singleton,
        ← Ideal.span_singleton_pow, ih, Finset.prod_insert hj]
  have hideal : (Ideal.span {a}) ^ p =
      (Ideal.span {b}) ^ p * ((Ideal.span {x i₀}) ^ c i₀ * Jrest) := by
    rw [Ideal.span_singleton_pow, hrel, ← Ideal.span_singleton_mul_span_singleton,
      ← Ideal.span_singleton_pow, hspan_prod Finset.univ,
      ← Finset.mul_prod_erase Finset.univ (fun i => (Ideal.span {x i}) ^ c i)
        (Finset.mem_univ i₀)]
  have hlhs : (Ideal.span {a}) ^ p = 𝔏 ^ (p * ka) * Ja ^ p := by
    rw [hJa, mul_pow, ← pow_mul, mul_comm ka p]
  have hrhs : (Ideal.span {b}) ^ p * ((Ideal.span {x i₀}) ^ c i₀ * Jrest) =
      𝔏 ^ (p * kb + c i₀) * (Jb ^ p * (Ji₀ ^ c i₀ * Jrest)) := by
    rw [hJb, hJi₀, mul_pow, mul_pow, ← pow_mul, mul_comm kb p, pow_add]
    ring
  rw [hlhs, hrhs] at hideal
  have hkeq : p * ka = p * kb + c i₀ :=
    huniq (p * ka) (p * kb + c i₀) (Ja ^ p) (Jb ^ p * (Ji₀ ^ c i₀ * Jrest))
      (hnd_pow p hndJa) (hnd_mul (hnd_pow p hndJb) (hnd_mul (hnd_pow (c i₀) hndJi₀) hndJrest))
      hideal
  exact ⟨ka - kb, by
    have hle : kb ≤ ka := by
      by_contra hlt
      have : p * ka < p * kb := Nat.mul_lt_mul_of_pos_left (by omega) hp
      omega
    rw [Nat.mul_sub_left_distrib]
    omega⟩

/-- Existence of a Galois-orbit `𝔽_p`-basis in `Fˣ / (Fˣ)^p`: for every prime `p` and every finite
Galois extension `F / ℚ`, there exists a nonzero element `α : F` whose Galois conjugates `γ α`
(`γ : F ≃ₐ[ℚ] F`) are `𝔽_p`-linearly independent modulo `p`-th powers in `Fˣ`. -/
private lemma exists_galois_orbit_kummer_indep (p : ℕ) (hp : p.Prime)
    (F : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ F] [IsGalois ℚ F] :
    ∃ α : F, α ≠ 0 ∧ ∀ (c : (F ≃ₐ[ℚ] F) → ZMod p) (β : F),
      β ^ p = (∏ γ : (F ≃ₐ[ℚ] F), (γ α) ^ (c γ).val) → c = 0 := by
  classical
  have : NumberField F := NumberField.mk
  have : Fact p.Prime := ⟨hp⟩
  set G := (F ≃ₐ[ℚ] F)
  have hcard_eq : Fintype.card G = Module.finrank ℚ F := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ F
  -- Case 1: `[F : ℚ] = 1` (take a rational prime `ℓ > p` and use its valuation on `ℚ`).
  by_cases hd1 : Module.finrank ℚ F = 1
  · have hG1 : Fintype.card G = 1 := hcard_eq.trans hd1
    have hsubG : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hG1.le
    rcases Nat.exists_infinite_primes (p + 1) with ⟨ℓ, _, hℓ_pr⟩
    refine ⟨(ℓ : F), Nat.cast_ne_zero.mpr hℓ_pr.ne_zero, fun c β hβ => ?_⟩
    funext γ
    have hγ1 : γ = 1 := Subsingleton.elim γ 1
    subst hγ1
    have huniv : (Finset.univ : Finset G) = {1} := by
      ext g
      simp [Subsingleton.elim g 1]
    rw [huniv, Finset.prod_singleton, AlgEquiv.one_apply] at hβ
    have hrat_surj : Function.Surjective (algebraMap ℚ F) := by
      let lm : ℚ →ₗ[ℚ] F := Algebra.linearMap ℚ F
      have hrange : LinearMap.range lm = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          ((LinearMap.finrank_range_of_inj (algebraMap ℚ F).injective).trans
            ((Module.finrank_self ℚ).trans hd1.symm))
      intro y
      exact LinearMap.mem_range.mp (hrange.symm ▸ Submodule.mem_top)
    rcases hrat_surj β with ⟨r, rfl⟩
    have hr_eq : r ^ p = (ℓ : ℚ) ^ (c 1).val :=
      (algebraMap ℚ F).injective (by simpa [map_pow, map_natCast] using hβ)
    have hr0 : r ≠ 0 := fun h => by
      rw [h, zero_pow hp.ne_zero] at hr_eq
      exact pow_ne_zero (c 1).val (Nat.cast_ne_zero.mpr hℓ_pr.ne_zero) hr_eq.symm
    have hnum_eq : r.num ^ p = (r.den : ℤ) ^ p * (ℓ : ℤ) ^ (c 1).val := by
      have h1 : (r * (r.den : ℚ)) ^ p = (r.den : ℚ) ^ p * (ℓ : ℚ) ^ (c 1).val := by
        rw [mul_pow, hr_eq, mul_comm]
      rw [Rat.mul_den_eq_num] at h1
      exact_mod_cast h1
    have hnat_eq : r.num.natAbs ^ p = r.den ^ p * ℓ ^ (c 1).val := by
      have h1 := congrArg Int.natAbs hnum_eq
      simpa [Int.natAbs_pow, Int.natAbs_mul] using h1
    have hfac := congrArg (fun n : ℕ => n.factorization ℓ) hnat_eq
    rw [Nat.factorization_pow, Nat.factorization_mul (pow_ne_zero p r.pos.ne')
      (pow_ne_zero _ hℓ_pr.ne_zero), Nat.factorization_pow, Nat.factorization_pow] at hfac
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hℓ_pr.factorization_self, mul_one] at hfac
    have hdvd_c : p ∣ (c 1).val := ⟨r.num.natAbs.factorization ℓ - r.den.factorization ℓ, by
      have hle : r.den.factorization ℓ ≤ r.num.natAbs.factorization ℓ := by
        by_contra hlt
        have : p * r.num.natAbs.factorization ℓ < p * r.den.factorization ℓ :=
          Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
        omega
      rw [Nat.mul_sub_left_distrib]
      omega⟩
    have hlt_c : (c 1).val < p := (c 1).val_lt
    have hval0 : (c 1).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_c hlt_c
    exact ZMod.val_injective p (by simpa using hval0)
  -- Case 2: `[F : ℚ] ≥ 2` (integral primitive element + Schur-Taylor + Dedekind Kronecker-delta).
  have hd_ge2 : 2 ≤ Module.finrank ℚ F := by
    have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
    omega
  -- Choose an algebraic integer `θ : 𝓞 F` generating `F` over `ℚ`.
  obtain ⟨θ₀, hθ₀_prim⟩ := Field.exists_primitive_element ℚ F
  have hθ₀_int_Q : IsIntegral ℚ θ₀ := Algebra.IsIntegral.isIntegral θ₀
  rcases IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors ℤ) θ₀
    hθ₀_int_Q with ⟨⟨kℤ, hkℤ⟩, hkθ_int⟩
  have hkℤ_ne : kℤ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hkℤ
  let θ : NumberField.RingOfIntegers F :=
    ⟨(kℤ : F) * θ₀, by
      have : (⟨kℤ, hkℤ⟩ : nonZeroDivisors ℤ) • θ₀ = (kℤ : F) * θ₀ := by
        change kℤ • θ₀ = (kℤ : F) * θ₀
        exact zsmul_eq_mul θ₀ kℤ
      rwa [this] at hkθ_int⟩
  have hθ_prim : IntermediateField.adjoin ℚ ({(θ : F)} : Set F) = ⊤ := by
    refine top_unique (hθ₀_prim ▸ IntermediateField.adjoin_le_iff.mpr ?_)
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    have hkF_ne : (kℤ : F) ≠ 0 := Int.cast_ne_zero.mpr hkℤ_ne
    have hθ_mem : (θ : F) ∈ IntermediateField.adjoin ℚ ({(θ : F)} : Set F) :=
      IntermediateField.mem_adjoin_simple_self ℚ (θ : F)
    have hk_mem : ((kℤ : F))⁻¹ ∈ IntermediateField.adjoin ℚ ({(θ : F)} : Set F) :=
      inv_mem ((IntermediateField.adjoin ℚ ({(θ : F)} : Set F)).intCast_mem kℤ)
    have heq : θ₀ = (kℤ : F)⁻¹ * (θ : F) := by
      change θ₀ = (kℤ : F)⁻¹ * ((kℤ : F) * θ₀)
      rw [inv_mul_cancel_left₀ hkF_ne]
    rw [heq]
    exact mul_mem hk_mem hθ_mem
  let mapO : G → (NumberField.RingOfIntegers F ≃+* NumberField.RingOfIntegers F) :=
    fun γ => NumberField.RingOfIntegers.mapRingEquiv γ.toRingEquiv
  have hmapO_coe : ∀ (γ : G) (x : NumberField.RingOfIntegers F),
      ((mapO γ x : NumberField.RingOfIntegers F) : F) = γ (x : F) := fun _ _ => rfl
  have hθ_sep_orbit : ∀ γ₁ γ₂ : G, mapO γ₁ θ = mapO γ₂ θ → γ₁ = γ₂ := by
    intro γ₁ γ₂ heq
    have heqF : γ₁ (θ : F) = γ₂ (θ : F) := congrArg Subtype.val heq
    have h1 : (γ₁.trans γ₂.symm) (θ : F) = (θ : F) := by
      change γ₂.symm (γ₁ (θ : F)) = (θ : F)
      rw [heqF, AlgEquiv.symm_apply_apply]
    let Efix : IntermediateField ℚ F :=
      { carrier := {x : F | (γ₁.trans γ₂.symm) x = x}
        algebraMap_mem' := fun q => (γ₁.trans γ₂.symm).commutes q
        zero_mem' := map_zero _
        one_mem' := map_one _
        add_mem' := fun {a b} ha hb => by
          change (γ₁.trans γ₂.symm) (a + b) = a + b; rw [map_add, ha, hb]
        mul_mem' := fun {a b} ha hb => by
          change (γ₁.trans γ₂.symm) (a * b) = a * b; rw [map_mul, ha, hb]
        inv_mem' := fun {a} ha => by
          change (γ₁.trans γ₂.symm) a⁻¹ = a⁻¹; rw [map_inv₀, ha] }
    have htop : Efix = ⊤ := top_unique (hθ_prim ▸ IntermediateField.adjoin_le_iff.mpr
      fun x hx => (Set.mem_singleton_iff.mp hx).symm ▸ h1)
    ext x
    have hx : γ₂.symm (γ₁ x) = x :=
      show x ∈ Efix from htop ▸ IntermediateField.mem_top
    have h2 := congrArg γ₂ hx
    rw [AlgEquiv.apply_symm_apply] at h2
    exact congrArg Subtype.val h2
  -- Minimal polynomial `P = minpoly ℤ (θ : F)` over `ℤ`: monic, degree `[F : ℚ] ≥ 2`, irred/ℚ.
  have hθF_intZ : IsIntegral ℤ (θ : F) := θ.2
  let P : Polynomial ℤ := minpoly ℤ (θ : F)
  have hP_mapQ : minpoly ℚ (θ : F) = P.map (Int.castRingHom ℚ) := by
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl]
    exact minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hθF_intZ
  have hP_mon : P.Monic := minpoly.monic hθF_intZ
  have hPQ_irr : Irreducible (P.map (Int.castRingHom ℚ)) :=
    hP_mapQ ▸ minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := ℚ) (θ : F))
  have hP_deg : P.natDegree = Module.finrank ℚ F := by
    have h1 : (minpoly ℚ (θ : F)).natDegree = Module.finrank ℚ F := by
      have hfr := IntermediateField.adjoin.finrank
        (Algebra.IsIntegral.isIntegral (R := ℚ) (θ : F))
      have htop_fr : Module.finrank ℚ ↥(IntermediateField.adjoin ℚ ({(θ : F)} : Set F)) =
          Module.finrank ℚ F := by
        rw [hθ_prim]
        exact (IntermediateField.topEquiv (F := ℚ) (E := F)).toLinearEquiv.finrank_eq
      exact hfr.symm.trans htop_fr
    rw [hP_mapQ, hP_mon.natDegree_map] at h1
    exact h1
  have hP_deg_ge2 : 2 ≤ P.natDegree := hP_deg.symm ▸ hd_ge2
  have hP0 : P.eval 0 ≠ 0 := by
    intro h0
    have hdvdX : Polynomial.X ∣ P.map (Int.castRingHom ℚ) := by
      refine Polynomial.X_dvd_iff.mpr ?_
      rw [Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero, h0, map_zero]
    rcases hdvdX with ⟨Q, hQ⟩
    rcases hPQ_irr.isUnit_or_isUnit hQ with hu | hu
    · exact Polynomial.not_isUnit_X hu
    · have hdQ : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hdP : (P.map (Int.castRingHom ℚ)).natDegree = 1 := by
        rw [hQ, Polynomial.natDegree_mul Polynomial.X_ne_zero hu.ne_zero,
          Polynomial.natDegree_X, hdQ]
      rw [hP_mon.natDegree_map] at hdP
      omega
  have hP_sep : (P.map (Int.castRingHom ℚ)).Separable := hPQ_irr.separable
  -- Factorization `P.map (Int.castRingHom F) = ∏ γ : G, (X - C (γ θ))`.
  have hP_split : P.map (Int.castRingHom F) =
      ∏ γ : G, (Polynomial.X - Polynomial.C (γ (θ : F))) := by
    set PF : Polynomial F := P.map (Int.castRingHom F)
    set RF : Polynomial F := ∏ γ : G, (Polynomial.X - Polynomial.C (γ (θ : F)))
    have hPF_mon : PF.Monic := hP_mon.map _
    have hRF_mon : RF.Monic := Polynomial.monic_prod_of_monic _ _
      fun γ _ => Polynomial.monic_X_sub_C _
    have hroot : ∀ γ : G, PF.IsRoot (γ (θ : F)) := by
      intro γ
      have h0 : Polynomial.aeval (θ : F) P = 0 := minpoly.aeval ℤ (θ : F)
      have hγ := congrArg γ h0
      rw [map_zero, Polynomial.aeval_def] at hγ
      rw [Polynomial.IsRoot.def, Polynomial.eval_map]
      have heq : Polynomial.eval₂ (Int.castRingHom F) (γ (θ : F)) P =
          γ (Polynomial.eval₂ (algebraMap ℤ F) (θ : F) P) := by
        have h1 := (Polynomial.hom_eval₂ P (algebraMap ℤ F) γ.toRingHom (θ : F)).symm
        have hcomp : γ.toRingHom.comp (algebraMap ℤ F) = Int.castRingHom F :=
          RingHom.ext_int _ _
        rw [hcomp] at h1
        exact h1
      exact heq.trans hγ
    have hRF_dvd : RF ∣ PF := by
      have haux : ∀ s : Finset G,
          (∏ γ ∈ s, (Polynomial.X - Polynomial.C (γ (θ : F)))) ∣ PF := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have hcop : IsCoprime (Polynomial.X - Polynomial.C (a (θ : F)))
              (∏ γ ∈ s, (Polynomial.X - Polynomial.C (γ (θ : F)))) :=
            IsCoprime.prod_right fun b hb =>
              Polynomial.pairwise_coprime_X_sub_C Function.injective_id
                (fun h : a (θ : F) = b (θ : F) =>
                  ha (hθ_sep_orbit a b (NumberField.RingOfIntegers.ext h) ▸ hb))
          exact hcop.mul_dvd (Polynomial.dvd_iff_isRoot.mpr (hroot a)) ih
      exact haux Finset.univ
    rcases hRF_dvd with ⟨U, hU⟩
    have hPF_deg : PF.natDegree = Fintype.card G := by
      rw [hP_mon.natDegree_map, hP_deg, hcard_eq]
    have hRF_deg : RF.natDegree = Fintype.card G := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
      simp
    have hU_ne : U ≠ 0 := fun h => hPF_mon.ne_zero (by simp [hU, h])
    have hU_deg : U.natDegree = 0 := by
      have hd := Polynomial.natDegree_mul hRF_mon.ne_zero hU_ne
      rw [← hU, hPF_deg, hRF_deg] at hd
      omega
    have hU_mon : U.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hU
      rw [Polynomial.leadingCoeff_mul, hPF_mon.leadingCoeff, hRF_mon.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hU1 : U = 1 := Polynomial.eq_one_of_monic_natDegree_zero hU_mon hU_deg
    rw [hU, hU1, mul_one]
  -- Different-like separator `δ = ∏_{γ ≠ 1} (θ - γ θ) ≠ 0` and its absolute norm `D ≠ 0`.
  let δ : NumberField.RingOfIntegers F :=
    ∏ γ ∈ Finset.univ.erase (1 : G), (θ - mapO γ θ)
  have hδ_ne : δ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun γ hγ =>
    sub_ne_zero.mpr fun heq =>
      (Finset.mem_erase.mp hγ).1
        (hθ_sep_orbit 1 γ
          ((show mapO 1 θ = θ from NumberField.RingOfIntegers.ext rfl).trans heq)).symm
  let D : ℕ := Ideal.absNorm (Ideal.span {δ})
  have hD_ne : D ≠ 0 :=
    mt Ideal.absNorm_eq_zero_iff.mp fun h => hδ_ne (Ideal.span_singleton_eq_bot.mp h)
  have hD_mem : (D : NumberField.RingOfIntegers F) ∈ Ideal.span {δ} :=
    Ideal.absNorm_mem (Ideal.span {δ})
  -- Apply Schur-Taylor with `M = p * D ≠ 0` to pick `ℓ` and `m₀` with `v_ℓ(P(m₀)) = 1`.
  rcases schur_taylor_exists_prime_val_one P (by omega) hP0 hP_sep
    (mul_ne_zero hp.ne_zero hD_ne) with ⟨ℓ, m₀, hℓ_pr, hℓ_ndvd, hℓ_Pm, hℓ_nsq_Pm⟩
  have hℓ_ndvd_D : ¬ ℓ ∣ D := fun hd => hℓ_ndvd (dvd_mul_of_dvd_right hd p)
  let αO : NumberField.RingOfIntegers F := (m₀ : NumberField.RingOfIntegers F) - θ
  have hprod_αO : ∏ γ : G, mapO γ αO = ((P.eval m₀ : ℤ) : NumberField.RingOfIntegers F) := by
    apply NumberField.RingOfIntegers.ext
    have hev := congrArg (Polynomial.eval (m₀ : F)) hP_split
    have hevL : (P.map (Int.castRingHom F)).eval (m₀ : F) = ((P.eval m₀ : ℤ) : F) := by
      rw [Polynomial.eval_map]
      exact (Polynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom F) m₀).symm
    rw [hevL, Polynomial.eval_prod] at hev
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
    have hcast_rhs : (((P.eval m₀ : ℤ) : NumberField.RingOfIntegers F) : F) =
        ((P.eval m₀ : ℤ) : F) :=
      map_intCast (algebraMap (NumberField.RingOfIntegers F) F) (P.eval m₀)
    push_cast
    rw [hcast_rhs, hev]
    refine Finset.prod_congr rfl fun γ _ => ?_
    change γ ((m₀ : F) - (θ : F)) = (m₀ : F) - γ (θ : F)
    rw [map_sub, map_intCast]
  have hPm_ne : P.eval m₀ ≠ 0 := fun h0 => hℓ_nsq_Pm (by simp [h0])
  have hαO_ne : αO ≠ 0 := fun h0 => by
    have h1 : (∏ γ : G, mapO γ αO) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (1 : G)) (by rw [h0, map_zero])
    rw [hprod_αO] at h1
    have h2 : ((P.eval m₀ : ℤ) : F) = 0 := congrArg Subtype.val h1
    exact hPm_ne (Int.cast_eq_zero.mp h2)
  have hnorm_αO : Algebra.norm ℤ αO = P.eval m₀ := by
    apply Int.cast_injective (α := ℚ)
    have hq : ((Algebra.norm ℤ αO : ℤ) : ℚ) = Algebra.norm ℚ (αO : F) :=
      Algebra.coe_norm_int αO
    rw [hq]
    apply (algebraMap ℚ F).injective
    rw [Algebra.norm_eq_prod_automorphisms ℚ (αO : F), map_intCast]
    have h2 := congrArg (algebraMap (NumberField.RingOfIntegers F) F) hprod_αO
    rw [map_prod, map_intCast] at h2
    exact (Finset.prod_congr rfl fun γ _ => rfl).trans h2
  -- Choose a prime ideal `𝔓` containing `ℓ`, hence some `mapO γ₀ αO`, and pull back to `𝔏`.
  have hℓ_ne_top : Ideal.span {(ℓ : NumberField.RingOfIntegers F)} ≠ ⊤ := by
    intro htop
    have hn1 : Ideal.absNorm (Ideal.span {(ℓ : NumberField.RingOfIntegers F)}) = 1 :=
      Ideal.absNorm_eq_one_iff.mpr htop
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast,
      Int.natAbs_pow, Int.natAbs_natCast, NumberField.RingOfIntegers.rank F] at hn1
    have hgt : 1 < ℓ ^ Module.finrank ℚ F := one_lt_pow₀ hℓ_pr.one_lt (by omega)
    omega
  rcases Ideal.exists_le_maximal _ hℓ_ne_top with ⟨𝔓, h𝔓_max, hℓ_le_𝔓⟩
  have h𝔓_pr : 𝔓.IsPrime := h𝔓_max.isPrime
  have hℓ_mem_𝔓 : (ℓ : NumberField.RingOfIntegers F) ∈ 𝔓 :=
    hℓ_le_𝔓 (Ideal.mem_span_singleton_self _)
  have hprod_mem_𝔓 : (∏ γ : G, mapO γ αO) ∈ 𝔓 := by
    rw [hprod_αO]
    rcases hℓ_Pm with ⟨u, hu⟩
    rw [hu, Int.cast_mul, Int.cast_natCast]
    exact 𝔓.mul_mem_right _ hℓ_mem_𝔓
  rcases h𝔓_pr.prod_mem_iff.mp hprod_mem_𝔓 with ⟨γ₀, _, hγ₀_mem⟩
  let 𝔏 : Ideal (NumberField.RingOfIntegers F) := 𝔓.comap (mapO γ₀).toRingHom
  have h𝔏_pr : 𝔏.IsPrime := Ideal.IsPrime.comap (mapO γ₀).toRingHom
  have hℓ_mem_𝔏 : (ℓ : NumberField.RingOfIntegers F) ∈ 𝔏 := by
    change mapO γ₀ (ℓ : NumberField.RingOfIntegers F) ∈ 𝔓
    simpa [map_natCast] using hℓ_mem_𝔓
  have h𝔏0 : 𝔏 ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot] at hℓ_mem_𝔏
    have h2 : (ℓ : F) = 0 := congrArg Subtype.val hℓ_mem_𝔏
    exact hℓ_pr.ne_zero (Nat.cast_eq_zero.mp h2)
  have hα_mem_𝔏 : αO ∈ 𝔏 := hγ₀_mem
  have hother_𝔏 : ∀ γ : G, γ ≠ 1 → mapO γ αO ∉ 𝔏 := by
    intro γ hγ1 hmem
    have hdiff : θ - mapO γ θ ∈ 𝔏 := by
      have heq : θ - mapO γ θ = mapO γ αO - αO := by
        simp only [αO, map_sub, map_intCast]
        ring
      rw [heq]
      exact 𝔏.sub_mem hmem hα_mem_𝔏
    have hδ_mem : δ ∈ 𝔏 := by
      have hγe : γ ∈ Finset.univ.erase (1 : G) := Finset.mem_erase.mpr ⟨hγ1, Finset.mem_univ γ⟩
      have hsplit : δ = (θ - mapO γ θ) *
          ∏ τ ∈ (Finset.univ.erase (1 : G)).erase γ, (θ - mapO τ θ) :=
        (Finset.mul_prod_erase _ _ hγe).symm
      rw [hsplit]
      exact 𝔏.mul_mem_right _ hdiff
    have hD_𝔏 : (D : NumberField.RingOfIntegers F) ∈ 𝔏 :=
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hδ_mem)) hD_mem
    have hcop : Nat.Coprime ℓ D := hℓ_pr.coprime_iff_not_dvd.mpr hℓ_ndvd_D
    have hgcd := Nat.gcd_eq_gcd_ab ℓ D
    rw [hcop.gcd_eq_one, Nat.cast_one] at hgcd
    have h1_𝔏 : (1 : NumberField.RingOfIntegers F) ∈ 𝔏 := by
      have hcast := congrArg (Int.cast (R := NumberField.RingOfIntegers F)) hgcd
      simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hcast
      rw [hcast]
      exact 𝔏.add_mem (𝔏.mul_mem_right _ hℓ_mem_𝔏) (𝔏.mul_mem_right _ hD_𝔏)
    exact h𝔏_pr.ne_top (𝔏.eq_top_of_isUnit_mem h1_𝔏 isUnit_one)
  have hnsq_𝔏 : ¬ 𝔏 ^ 2 ∣ Ideal.span {αO} := by
    rintro ⟨J, hJ⟩
    have hnJ := congrArg Ideal.absNorm hJ
    rw [map_mul, map_pow, Ideal.absNorm_span_singleton, hnorm_αO] at hnJ
    have hℓ_dvd_norm : ℓ ∣ Ideal.absNorm 𝔏 := by
      have hd1 : 𝔏 ∣ Ideal.span {(ℓ : NumberField.RingOfIntegers F)} :=
        Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hℓ_mem_𝔏))
      rcases hd1 with ⟨J', hJ'⟩
      have hd2 : Ideal.absNorm 𝔏 ∣ ℓ ^ Module.finrank ℤ (NumberField.RingOfIntegers F) := by
        refine ⟨Ideal.absNorm J', ?_⟩
        have := congrArg Ideal.absNorm hJ'
        rwa [map_mul, Ideal.absNorm_span_singleton, Algebra.norm_natCast,
          Int.natAbs_pow, Int.natAbs_natCast] at this
      rcases (Nat.dvd_prime_pow hℓ_pr).mp hd2 with ⟨t, _, ht⟩
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · exfalso
        exact h𝔏_pr.ne_top (Ideal.absNorm_eq_one_iff.mp (by simpa using ht))
      · rw [ht]
        exact dvd_pow_self ℓ htpos.ne'
    have hsq_nat : ℓ ^ 2 ∣ (P.eval m₀).natAbs :=
      dvd_trans (pow_dvd_pow_of_dvd hℓ_dvd_norm 2) ⟨Ideal.absNorm J, hnJ⟩
    have hsq_int : (ℓ : ℤ) ^ 2 ∣ P.eval m₀ := by
      have := Int.natCast_dvd.mpr hsq_nat
      simpa [Nat.cast_pow] using this
    exact hℓ_nsq_Pm hsq_int
  -- Conclude `𝔽_p`-independence of `{γ (αO : F)}_{γ : G}` modulo `(Fˣ)^p` by translating `𝔏`.
  refine ⟨(αO : F), fun h => hαO_ne (NumberField.RingOfIntegers.ext h), fun c β hβ => ?_⟩
  have hβ0 : β ≠ 0 := fun h0 => by
    rw [h0, zero_pow hp.ne_zero] at hβ
    refine Finset.prod_ne_zero_iff.mpr (fun γ _ => pow_ne_zero _ ?_) hβ.symm
    exact (map_ne_zero_iff γ γ.injective).mpr fun h =>
      hαO_ne (NumberField.RingOfIntegers.ext h)
  rcases IsFractionRing.div_surjective (A := NumberField.RingOfIntegers F) β with
    ⟨num, den, hden_mem, hdiv⟩
  have hden0 : den ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hden_mem
  have hdenF0 : (den : F) ≠ 0 := fun h => hden0 (NumberField.RingOfIntegers.ext h)
  have hnum0 : num ≠ 0 := fun h => hβ0 (by simp [← hdiv, h])
  have hrelO : num ^ p = den ^ p * ∏ γ : G, (mapO γ αO) ^ (c γ).val := by
    apply NumberField.RingOfIntegers.ext
    have h1 : ((num : F) / (den : F)) ^ p = ∏ γ : G, (γ (αO : F)) ^ (c γ).val := by
      simpa [← hdiv] using hβ
    rw [div_pow, div_eq_iff (pow_ne_zero p hdenF0)] at h1
    push_cast
    rw [h1, mul_comm]
    rfl
  funext γ₀'
  -- Apply `mapO (γ₀'⁻¹)` to `hrelO` so `γ₀'` moves to `1`, then use `𝔏`!
  have hrel_shift : (mapO γ₀'⁻¹ num) ^ p =
      (mapO γ₀'⁻¹ den) ^ p * ∏ δ' : G, (mapO δ' αO) ^ (c (γ₀' * δ')).val := by
    have h1 := congrArg (mapO γ₀'⁻¹) hrelO
    simp only [map_mul, map_pow, map_prod] at h1
    rw [h1]
    congr 1
    refine Finset.prod_bij (fun γ _ => γ₀'⁻¹ * γ) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => mul_left_cancel h)
      (fun δ' _ => ⟨γ₀' * δ', Finset.mem_univ _, by group⟩)
      (fun γ _ => ?_)
    have hmap_mul : mapO γ₀'⁻¹ (mapO γ αO) = mapO (γ₀'⁻¹ * γ) αO :=
      NumberField.RingOfIntegers.ext rfl
    simp [hmap_mul]
  have hdvd : p ∣ (c (γ₀' * 1)).val :=
    ringOfIntegers_dvd_exp_of_kronecker_prime hp.pos 𝔏 h𝔏0 (fun δ' => mapO δ' αO)
      (1 : G)
      (by simpa [show mapO 1 αO = αO from NumberField.RingOfIntegers.ext rfl] using hα_mem_𝔏)
      (by simpa [show mapO 1 αO = αO from NumberField.RingOfIntegers.ext rfl] using hnsq_𝔏)
      (fun δ' hδ' => hother_𝔏 δ' hδ')
      (fun h => hnum0 ((mapO γ₀'⁻¹).injective (h.trans (map_zero _).symm)))
      (fun h => hden0 ((mapO γ₀'⁻¹).injective (h.trans (map_zero _).symm)))
      (fun δ' => (c (γ₀' * δ')).val) hrel_shift
  rw [mul_one] at hdvd
  have hval0 : (c γ₀').val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (c γ₀').val_lt
  exact ZMod.val_injective p (by simpa using hval0)

/-- In any field containing a primitive `p`-th root of unity `ζ` (`p` prime), every solution of
`u ^ p = v ^ p` with `v ≠ 0` has the form `u = ζ ^ k.val * v` for a unique `k : ZMod p`. -/
private lemma eq_zeta_pow_mul_of_pow_eq {K : Type*} [Field K] {p : ℕ} (hp : p.Prime)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {u v : K} (hv : v ≠ 0) (huv : u ^ p = v ^ p) :
    ∃! k : ZMod p, u = ζ ^ k.val * v := by
  have : Fact p.Prime := ⟨hp⟩
  have hrat : (u / v) ^ p = 1 := by rw [div_pow, huv, div_self (pow_ne_zero p hv)]
  have hsplit : (Polynomial.X ^ p - 1 : Polynomial K) =
      ∏ k : ZMod p, (Polynomial.X - Polynomial.C (ζ ^ k.val)) := by
    have hinj : ∀ k₁ k₂ : ZMod p, ζ ^ k₁.val = ζ ^ k₂.val → k₁ = k₂ := fun k₁ k₂ h =>
      ZMod.val_injective p (hζ.pow_inj k₁.val_lt k₂.val_lt h)
    have hdvd : (∏ k : ZMod p, (Polynomial.X - Polynomial.C (ζ ^ k.val))) ∣
        (Polynomial.X ^ p - 1 : Polynomial K) := by
      have haux : ∀ s : Finset (ZMod p),
          (∏ k ∈ s, (Polynomial.X - Polynomial.C (ζ ^ k.val))) ∣
            (Polynomial.X ^ p - 1 : Polynomial K) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have hcop : IsCoprime (Polynomial.X - Polynomial.C (ζ ^ a.val))
              (∏ k ∈ s, (Polynomial.X - Polynomial.C (ζ ^ k.val))) :=
            IsCoprime.prod_right fun b hb =>
              Polynomial.pairwise_coprime_X_sub_C Function.injective_id
                (fun h : ζ ^ a.val = ζ ^ b.val => ha (hinj a b h ▸ hb))
          have hroot : (Polynomial.X ^ p - 1 : Polynomial K).IsRoot (ζ ^ a.val) := by
            rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_one, ← pow_mul, mul_comm a.val p, pow_mul, hζ.pow_eq_one, one_pow,
              sub_self]
          exact hcop.mul_dvd (Polynomial.dvd_iff_isRoot.mpr hroot) ih
      exact haux Finset.univ
    rcases hdvd with ⟨Q, hQ⟩
    have hmonL : (Polynomial.X ^ p - 1 : Polynomial K).Monic :=
      Polynomial.monic_X_pow_sub_C 1 hp.ne_zero
    have hmonR : (∏ k : ZMod p, (Polynomial.X - Polynomial.C (ζ ^ k.val))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hQ0 : Q ≠ 0 := fun h => hmonL.ne_zero (by simp [hQ, h])
    have hdegL : (Polynomial.X ^ p - 1 : Polynomial K).natDegree = p :=
      Polynomial.natDegree_X_pow_sub_C
    have hdegR : (∏ k : ZMod p, (Polynomial.X - Polynomial.C (ζ ^ k.val))).natDegree = p := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, ZMod.card p,
        smul_eq_mul, mul_one]
    have hdegQ : Q.natDegree = 0 := by
      have hd := Polynomial.natDegree_mul hmonR.ne_zero hQ0
      rw [← hQ, hdegL, hdegR] at hd
      omega
    have hmonQ : Q.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hQ
      rw [Polynomial.leadingCoeff_mul, hmonL.leadingCoeff, hmonR.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    rw [hQ, Polynomial.eq_one_of_monic_natDegree_zero hmonQ hdegQ, mul_one]
  have hev := congrArg (Polynomial.eval (u / v)) hsplit
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    hrat, sub_self, Polynomial.eval_prod, Polynomial.eval_C] at hev
  rcases Finset.prod_eq_zero_iff.mp hev.symm with ⟨k, _, hk⟩
  refine ⟨k, (div_eq_iff hv).mp (sub_eq_zero.mp hk), fun k' hk' => ?_⟩
  have heq : ζ ^ k'.val = ζ ^ k.val :=
    mul_right_cancel₀ hv (hk'.symm.trans ((div_eq_iff hv).mp (sub_eq_zero.mp hk)))
  exact ZMod.val_injective p (hζ.pow_inj k'.val_lt k.val_lt heq)

/-- Elementary single-step Kummer degree and automorphism lemma: if `K` is a field containing a
primitive `p`-th root of unity `ζ` (`p` prime), `K ≤ Ω`, and `b : Ω` satisfies
`b ^ p = algebraMap K Ω a` with `∀ y : K, y ^ p ≠ a`, then `Module.finrank K K⟮b⟯ = p` and there
exists `τ : K⟮b⟯ ≃ₐ[K] K⟮b⟯` sending `b` to `ζ * b`. -/
private lemma kummer_single_step {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {p : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p) {a : K} {b : Ω}
    (hb : b ^ p = algebraMap K Ω a) (hna : ∀ y : K, y ^ p ≠ a) :
    Module.finrank K ↥(IntermediateField.adjoin K ({b} : Set Ω)) = p ∧
    ∃ τ : ↥(IntermediateField.adjoin K ({b} : Set Ω)) ≃ₐ[K]
        ↥(IntermediateField.adjoin K ({b} : Set Ω)),
      (τ ⟨b, IntermediateField.mem_adjoin_simple_self K b⟩).1 = algebraMap K Ω ζ * b := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : a ≠ 0 := fun h => hna 0 (by rw [h, zero_pow hp.ne_zero])
  have hb0 : b ≠ 0 := fun h => ha0 ((algebraMap K Ω).injective
    (by rw [← hb, h, zero_pow hp.ne_zero, map_zero]))
  have hζΩ : IsPrimitiveRoot (algebraMap K Ω ζ) p := hζ.map_of_injective (algebraMap K Ω).injective
  let Xpa : Polynomial K := Polynomial.X ^ p - Polynomial.C a
  have hXpa_aeval : Polynomial.aeval b Xpa = 0 := by
    simp [Xpa, hb]
  have hb_int : IsIntegral K b :=
    ⟨Xpa, Polynomial.monic_X_pow_sub_C a hp.ne_zero, hXpa_aeval⟩
  let f : Polynomial K := minpoly K b
  have hf_mon : f.Monic := minpoly.monic hb_int
  have hf_dvd : f ∣ Xpa := minpoly.dvd K b hXpa_aeval
  -- Factor `Xpa.map (algebraMap K Ω) = ∏ k : ZMod p, (X - C (ζ^k * b))` in `Ω[X]`.
  have hroots_inj : ∀ k₁ k₂ : ZMod p,
      (algebraMap K Ω ζ) ^ k₁.val * b = (algebraMap K Ω ζ) ^ k₂.val * b → k₁ = k₂ :=
    fun k₁ k₂ h => ZMod.val_injective p
      (hζΩ.pow_inj k₁.val_lt k₂.val_lt (mul_right_cancel₀ hb0 h))
  have hXpa_split : Xpa.map (algebraMap K Ω) =
      ∏ k : ZMod p, (Polynomial.X - Polynomial.C ((algebraMap K Ω ζ) ^ k.val * b)) := by
    have hdvd : (∏ k : ZMod p, (Polynomial.X - Polynomial.C ((algebraMap K Ω ζ) ^ k.val * b))) ∣
        Xpa.map (algebraMap K Ω) := by
      have haux : ∀ s : Finset (ZMod p),
          (∏ k ∈ s, (Polynomial.X - Polynomial.C ((algebraMap K Ω ζ) ^ k.val * b))) ∣
            Xpa.map (algebraMap K Ω) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert k s hk ih =>
          rw [Finset.prod_insert hk]
          have hcop : IsCoprime (Polynomial.X - Polynomial.C ((algebraMap K Ω ζ) ^ k.val * b))
              (∏ j ∈ s, (Polynomial.X - Polynomial.C ((algebraMap K Ω ζ) ^ j.val * b))) :=
            IsCoprime.prod_right fun j hj =>
              Polynomial.pairwise_coprime_X_sub_C Function.injective_id
                (fun h : (algebraMap K Ω ζ) ^ k.val * b = (algebraMap K Ω ζ) ^ j.val * b =>
                  hk (hroots_inj k j h ▸ hj))
          have hrt : (Xpa.map (algebraMap K Ω)).IsRoot ((algebraMap K Ω ζ) ^ k.val * b) := by
            simp only [Xpa, Polynomial.IsRoot.def, Polynomial.map_sub, Polynomial.map_pow,
              Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow,
              Polynomial.eval_X, Polynomial.eval_C, mul_pow, hb]
            rw [← pow_mul, mul_comm k.val p, pow_mul, hζΩ.pow_eq_one, one_pow, one_mul, sub_self]
          exact hcop.mul_dvd (Polynomial.dvd_iff_isRoot.mpr hrt) ih
      exact haux Finset.univ
    rcases hdvd with ⟨Q, hQ⟩
    have hmL : (Xpa.map (algebraMap K Ω)).Monic :=
      (Polynomial.monic_X_pow_sub_C a hp.ne_zero).map _
    have hmR : (∏ k : ZMod p,
        (Polynomial.X - Polynomial.C ((algebraMap K Ω ζ) ^ k.val * b))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hQ0 : Q ≠ 0 := fun h => hmL.ne_zero (by simp [hQ, h])
    have hdL : (Xpa.map (algebraMap K Ω)).natDegree = p := by
      rw [(Polynomial.monic_X_pow_sub_C a hp.ne_zero).natDegree_map]
      exact Polynomial.natDegree_X_pow_sub_C
    have hdR : (∏ k : ZMod p,
        (Polynomial.X - Polynomial.C ((algebraMap K Ω ζ) ^ k.val * b))).natDegree = p := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, ZMod.card p,
        smul_eq_mul, mul_one]
    have hdQ : Q.natDegree = 0 := by
      have hd := Polynomial.natDegree_mul hmR.ne_zero hQ0
      rw [← hQ, hdL, hdR] at hd
      omega
    have hmQ : Q.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hQ
      rw [Polynomial.leadingCoeff_mul, hmL.leadingCoeff, hmR.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    rw [hQ, Polynomial.eq_one_of_monic_natDegree_zero hmQ hdQ, mul_one]
  -- Deduce `f.map = ∏ k ∈ S, (X - C (ζ^k * b))` for some `S : Finset (ZMod p)`.
  have hsub_prod : ∀ (s : Finset (ZMod p)) (g : Polynomial Ω), g.Monic →
      g ∣ (∏ k ∈ s, (Polynomial.X - Polynomial.C ((algebraMap K Ω ζ) ^ k.val * b))) →
      ∃ t ⊆ s, g = ∏ k ∈ t, (Polynomial.X - Polynomial.C ((algebraMap K Ω ζ) ^ k.val * b)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro g hg hd
      simp only [Finset.prod_empty, isUnit_iff_dvd_one.symm] at hd
      exact ⟨∅, Finset.Subset.refl _,
        by simp [Polynomial.eq_one_of_monic_natDegree_zero hg
          (Polynomial.natDegree_eq_zero_of_isUnit hd)]⟩
    | insert k s hk ih =>
      intro g hg hd
      rw [Finset.prod_insert hk] at hd
      set lin := Polynomial.X - Polynomial.C ((algebraMap K Ω ζ) ^ k.val * b)
      have hlin_pr : Prime lin := Polynomial.prime_X_sub_C _
      by_cases hld : lin ∣ g
      · rcases hld with ⟨g₁, rfl⟩
        have hg₁_mon : g₁.Monic := by
          have hlin_mon : lin.Monic := Polynomial.monic_X_sub_C _
          exact Polynomial.Monic.of_mul_monic_left hlin_mon hg
        have hd₁ : g₁ ∣ ∏ j ∈ s,
            (Polynomial.X - Polynomial.C ((algebraMap K Ω ζ) ^ j.val * b)) :=
          (mul_dvd_mul_iff_left hlin_pr.ne_zero).mp hd
        rcases ih g₁ hg₁_mon hd₁ with ⟨t, hts, rfl⟩
        have hkt : k ∉ t := fun h => hk (hts h)
        exact ⟨insert k t, Finset.insert_subset_insert k hts, by rw [Finset.prod_insert hkt]⟩
      · have hlin_irr : Irreducible lin :=
          Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_sub_C _)
        have hcop : IsCoprime g lin := (hlin_irr.coprime_iff_not_dvd.mpr hld).symm
        have hd₁ : g ∣ ∏ j ∈ s,
            (Polynomial.X - Polynomial.C ((algebraMap K Ω ζ) ^ j.val * b)) :=
          hcop.dvd_of_dvd_mul_left hd
        rcases ih g hg hd₁ with ⟨t, hts, ht⟩
        exact ⟨t, Finset.Subset.trans hts (Finset.subset_insert k s), ht⟩
  have hf_map_dvd : f.map (algebraMap K Ω) ∣
      ∏ k : ZMod p, (Polynomial.X - Polynomial.C ((algebraMap K Ω ζ) ^ k.val * b)) := by
    rw [← hXpa_split]
    exact Polynomial.map_dvd (algebraMap K Ω) hf_dvd
  rcases hsub_prod Finset.univ (f.map (algebraMap K Ω)) (hf_mon.map _) hf_map_dvd with
    ⟨S, _, hS_eq⟩
  set d := f.natDegree
  have hd_card : S.card = d := by
    have h1 := congrArg Polynomial.natDegree hS_eq
    rw [hf_mon.natDegree_map,
      Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _] at h1
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] at h1
    exact h1.symm
  have hd_pos : 0 < d := minpoly.natDegree_pos hb_int
  have hd_le : d ≤ p := by
    have h1 : S.card ≤ Fintype.card (ZMod p) := S.card_le_univ
    rw [hd_card, ZMod.card p] at h1
    exact h1
  -- Evaluate `hS_eq` at `0` to get `b ^ d ∈ range (algebraMap K Ω)`, forcing `d = p`.
  have hbd_in_K : ∃ c : K, b ^ d = algebraMap K Ω c := by
    have hev := congrArg (Polynomial.eval 0) hS_eq
    rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.eval_prod] at hev
    have hprod0 : (∏ k ∈ S,
        (Polynomial.X - Polynomial.C ((algebraMap K Ω ζ) ^ k.val * b)).eval 0) =
        algebraMap K Ω ((-1 : K) ^ S.card * ∏ k ∈ S, ζ ^ k.val) * b ^ S.card := by
      have h1 : ∀ k : ZMod p,
          (Polynomial.X - Polynomial.C ((algebraMap K Ω ζ) ^ k.val * b)).eval 0 =
            (algebraMap K Ω ((-1 : K) * ζ ^ k.val)) * b := fun k => by simp
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const]
      congr 1
      rw [← map_prod, Finset.prod_mul_distrib, Finset.prod_const]
    rw [hprod0, hd_card] at hev
    set u : K := (-1 : K) ^ d * ∏ k ∈ S, ζ ^ k.val
    have hu0 : u ≠ 0 := mul_ne_zero (pow_ne_zero d (neg_ne_zero.mpr one_ne_zero))
      (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hζ.ne_zero hp.ne_zero))
    have huΩ0 : algebraMap K Ω u ≠ 0 :=
      fun h => hu0 ((algebraMap K Ω).injective (h.trans (map_zero _).symm))
    refine ⟨f.coeff 0 * u⁻¹, mul_left_cancel₀ huΩ0 ?_⟩
    have hmap_inv : algebraMap K Ω (f.coeff 0 * u⁻¹) =
        algebraMap K Ω (f.coeff 0) * (algebraMap K Ω u)⁻¹ := by
      rw [map_mul, map_inv₀]
    have hev' : algebraMap K Ω (f.coeff 0) = algebraMap K Ω u * b ^ d := hev
    rw [← hev', hmap_inv, ← mul_assoc,
      mul_comm (algebraMap K Ω u) (algebraMap K Ω (f.coeff 0)), mul_assoc,
      mul_inv_cancel₀ huΩ0, mul_one]
  have hd_eq_p : d = p := by
    by_contra hne
    have hlt : d < p := lt_of_le_of_ne hd_le hne
    have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hd_pos hlt)).symm
    have hgcd := Nat.gcd_eq_gcd_ab d p
    rw [hcop.gcd_eq_one, Nat.cast_one] at hgcd
    rcases hbd_in_K with ⟨c, hc⟩
    let y : K := c ^ (Nat.gcdA d p) * a ^ (Nat.gcdB d p)
    have hby : b = algebraMap K Ω y := by
      calc b = b ^ (1 : ℤ) := (zpow_one b).symm
        _ = b ^ ((d : ℤ) * Nat.gcdA d p + (p : ℤ) * Nat.gcdB d p) := by rw [← hgcd]
        _ = (b ^ d) ^ (Nat.gcdA d p) * (b ^ p) ^ (Nat.gcdB d p) := by
            rw [zpow_add₀ hb0, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
        _ = algebraMap K Ω y := by simp [y, hc, hb, map_mul, map_zpow₀]
    refine hna y ((algebraMap K Ω).injective ?_)
    rw [map_pow, ← hby, hb]
  have hf_eq : f = Xpa := by
    rcases hf_dvd with ⟨Q, hQ⟩
    have hmX : Xpa.Monic := Polynomial.monic_X_pow_sub_C a hp.ne_zero
    have hQ0 : Q ≠ 0 := fun h => hmX.ne_zero (by simp [hQ, h])
    have hdX : Xpa.natDegree = p := Polynomial.natDegree_X_pow_sub_C
    have hdQ : Q.natDegree = 0 := by
      have hd := Polynomial.natDegree_mul hf_mon.ne_zero hQ0
      rw [← hQ, hdX, show f.natDegree = p from hd_eq_p] at hd
      omega
    have hmQ : Q.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hQ
      rw [Polynomial.leadingCoeff_mul, hmX.leadingCoeff, hf_mon.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    rw [hQ, Polynomial.eq_one_of_monic_natDegree_zero hmQ hdQ, mul_one]
  have hfinrank : Module.finrank K ↥(IntermediateField.adjoin K ({b} : Set Ω)) = p :=
    (IntermediateField.adjoin.finrank hb_int).trans hd_eq_p
  -- Build `τ : K⟮b⟯ ≃ₐ[K] K⟮b⟯` sending `b` to `ζ * b` via `adjoin.powerBasis`.
  let pb := IntermediateField.adjoin.powerBasis hb_int
  let b' : ↥(IntermediateField.adjoin K ({b} : Set Ω)) :=
    ⟨algebraMap K Ω ζ * b,
      mul_mem ((IntermediateField.adjoin K ({b} : Set Ω)).algebraMap_mem ζ)
        (IntermediateField.mem_adjoin_simple_self K b)⟩
  have hb'_aeval : Polynomial.aeval b' (minpoly K pb.gen) = 0 := by
    apply Subtype.ext
    have hgen : pb.gen = ⟨b, IntermediateField.mem_adjoin_simple_self K b⟩ :=
      IntermediateField.adjoin.powerBasis_gen hb_int
    have hmp : minpoly K pb.gen = Xpa := by
      rw [hgen, ← minpoly.algebraMap_eq (IntermediateField.adjoin K ({b} : Set Ω)).val.injective]
      exact hf_eq
    rw [hmp]
    simp only [Xpa, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change (algebraMap K Ω ζ * b) ^ p - algebraMap K Ω a = 0
    rw [mul_pow, hζΩ.pow_eq_one, one_mul, hb, sub_self]
  let hom : ↥(IntermediateField.adjoin K ({b} : Set Ω)) →ₐ[K]
      ↥(IntermediateField.adjoin K ({b} : Set Ω)) := pb.lift b' hb'_aeval
  have : FiniteDimensional K ↥(IntermediateField.adjoin K ({b} : Set Ω)) := pb.finite
  have hbij : Function.Bijective hom :=
    ⟨hom.toRingHom.injective, LinearMap.injective_iff_surjective.mp hom.toRingHom.injective⟩
  let τ : ↥(IntermediateField.adjoin K ({b} : Set Ω)) ≃ₐ[K]
      ↥(IntermediateField.adjoin K ({b} : Set Ω)) := AlgEquiv.ofBijective hom hbij
  refine ⟨hfinrank, τ, ?_⟩
  have h1 : τ pb.gen = b' := pb.lift_gen b' hb'_aeval
  rw [IntermediateField.adjoin.powerBasis_gen hb_int] at h1
  exact congrArg Subtype.val h1

/-- Any proper intermediate field of a prime-degree field extension equals `⊥`. -/
private lemma intermediateField_eq_bot_of_prime_finrank {K E : Type*} [Field K] [Field E]
    [Algebra K E] [FiniteDimensional K E] {p : ℕ} (hp : p.Prime)
    (hfr : Module.finrank K E = p) (F : IntermediateField K E) (hne : F ≠ ⊤) :
    F = ⊥ := by
  have hmul := Module.finrank_mul_finrank K ↥F E
  rw [hfr] at hmul
  rcases hp.eq_one_or_self_of_dvd _ ⟨Module.finrank ↥F E, hmul.symm⟩ with h1 | hp'
  · exact IntermediateField.finrank_eq_one_iff.mp h1
  · exfalso
    have hfr1 : Module.finrank ↥F E = 1 :=
      mul_left_cancel₀ hp.ne_zero ((hp' ▸ hmul).trans (mul_one p).symm)
    have hrange : LinearMap.range (Algebra.linearMap ↥F E) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        ((LinearMap.finrank_range_of_inj (algebraMap ↥F E).injective).trans
          ((Module.finrank_self ↥F).trans hfr1.symm))
    refine hne (top_unique fun u _ => ?_)
    rcases LinearMap.mem_range.mp (hrange.symm ▸ Submodule.mem_top : u ∈ _) with ⟨v, rfl⟩
    exact v.2

/-- Multi-step Kummer degree theorem: adjoining `p`-th roots `b i` (`(b i)^p = α i ∈ F`) of an
`𝔽_p`-independent family `{α i}_{i : ι}` over a finite extension `F / ℚ` containing a primitive
`p`-th root of unity `ζ` multiplies `[F : ℚ]` by `p ^ (Fintype.card ι)`. -/
private lemma kummer_multi_step_finrank {p : ℕ} (hp : p.Prime) {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    (F : IntermediateField ℚ Ω) [FiniteDimensional ℚ F] {ζ : Ω} (hζF : ζ ∈ F)
    (hζ : IsPrimitiveRoot ζ p) {ι : Type*} [Fintype ι] (α b : ι → Ω)
    (hαF : ∀ i, α i ∈ F) (hα0 : ∀ i, α i ≠ 0) (hb : ∀ i, b i ^ p = α i)
    (hindep : ∀ (c : ι → ZMod p), ∀ y ∈ F, y ^ p = (∏ i : ι, α i ^ (c i).val) → c = 0) :
    FiniteDimensional ℚ ↥(IntermediateField.adjoin ℚ ((F : Set Ω) ∪ Set.range b)) ∧
    Module.finrank ℚ ↥(IntermediateField.adjoin ℚ ((F : Set Ω) ∪ Set.range b)) =
      Module.finrank ℚ F * p ^ Fintype.card ι := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let Fs : Finset ι → IntermediateField ℚ Ω := fun s =>
    IntermediateField.adjoin ℚ ((F : Set Ω) ∪ (b '' (s : Set ι)))
  have hF_le : ∀ s : Finset ι, F ≤ Fs s := fun s x hx =>
    IntermediateField.subset_adjoin ℚ _ (Or.inl hx)
  have hstep : ∀ s : Finset ι,
      FiniteDimensional ℚ ↥(Fs s) ∧
      Module.finrank ℚ ↥(Fs s) = Module.finrank ℚ F * p ^ s.card ∧
      ∀ (c : ι → ZMod p), (∀ i ∈ s, c i = 0) →
        ∀ y ∈ Fs s, y ^ p = (∏ i : ι, α i ^ (c i).val) → c = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hFs0 : Fs ∅ = F := by
        simp only [Fs, Finset.coe_empty, Set.image_empty, Set.union_empty,
          IntermediateField.adjoin_self]
      rw [hFs0]
      exact ⟨inferInstance, by simp, fun c _ y hy h => hindep c y hy h⟩
    | insert i₀ s hi₀ ih =>
      rcases ih with ⟨hFD, hfr, hind_s⟩
      have hle_ins : Fs s ≤ Fs (insert i₀ s) :=
        IntermediateField.adjoin.mono ℚ _ _ (Set.union_subset_union_right _
          (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert i₀ s))))
      -- View `Fs (insert i₀ s)` as the simple extension `(Fs s)⟮b i₀⟯`.
      set K := ↥(Fs s)
      let ζK : K := ⟨ζ, hF_le s hζF⟩
      have hζK : IsPrimitiveRoot ζK p :=
        hζ.of_map_of_injective (Fs s).val.injective
      let aK : K := ⟨α i₀, hF_le s (hαF i₀)⟩
      have hb_pow : b i₀ ^ p = algebraMap K Ω aK := hb i₀
      have hna : ∀ y : K, y ^ p ≠ aK := by
        intro y hy
        let c₀ : ι → ZMod p := fun i => if i = i₀ then 1 else 0
        have hc₀_s : ∀ i ∈ s, c₀ i = 0 := fun i hi =>
          if_neg (fun h : i = i₀ => hi₀ (h ▸ hi))
        have hprod : (∏ i : ι, α i ^ (c₀ i).val) = α i₀ := by
          rw [Finset.prod_eq_single i₀]
          · have : Fact (1 < p) := ⟨hp.one_lt⟩
            simp [c₀, ZMod.val_one]
          · intro i _ hne
            simp [c₀, hne]
          · intro h
            exact False.elim (h (Finset.mem_univ i₀))
        have hyΩ : y.1 ^ p = ∏ i : ι, α i ^ (c₀ i).val := by
          rw [hprod]
          exact congrArg Subtype.val hy
        have hc0 := congrFun (hind_s c₀ hc₀_s y.1 y.2 hyΩ) i₀
        simp [c₀] at hc0
      rcases kummer_single_step hp hζK hb_pow hna with ⟨hfr_step, τ, hτb⟩
      let E : IntermediateField ↥(Fs s) Ω := IntermediateField.adjoin ↥(Fs s) ({b i₀} : Set Ω)
      have : IsScalarTower ℚ ↥(Fs s) Ω :=
        ⟨fun q x y => by
          rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]
          have hq : algebraMap ↥(Fs s) Ω (algebraMap ℚ ↥(Fs s) q) = algebraMap ℚ Ω q :=
            RingHom.congr_fun
              (RingHom.ext_rat ((algebraMap ↥(Fs s) Ω).comp (algebraMap ℚ ↥(Fs s)))
                (algebraMap ℚ Ω)) q
          rw [hq, mul_assoc]⟩
      have hE_eq : E.restrictScalars ℚ = Fs (insert i₀ s) := by
        apply le_antisymm
        · intro x hx
          let target : IntermediateField ↥(Fs s) Ω :=
            { (Fs (insert i₀ s)).toSubfield with
              algebraMap_mem' := fun c => hle_ins c.2 }
          have hsub : E ≤ target := by
            rw [IntermediateField.adjoin_le_iff]
            rintro _ rfl
            exact IntermediateField.subset_adjoin ℚ _
              (Or.inr ⟨i₀, Finset.mem_insert_self i₀ s, rfl⟩)
          exact hsub hx
        · rw [IntermediateField.adjoin_le_iff]
          rintro x (hxF | ⟨i, hi, rfl⟩)
          · exact E.algebraMap_mem ⟨x, hF_le s hxF⟩
          · rcases Finset.mem_insert.mp hi with hii | his
            · rw [hii]
              exact IntermediateField.mem_adjoin_simple_self ↥(Fs s) (b i₀)
            · exact E.algebraMap_mem
                ⟨b i, IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨i, his, rfl⟩)⟩
      have : FiniteDimensional ↥(Fs s) ↥E :=
        Module.finite_of_finrank_pos (by rw [hfr_step]; exact hp.pos)
      have hFD_E : FiniteDimensional ℚ ↥E := Module.Finite.trans ↥(Fs s) ↥E
      have hfr_E : Module.finrank ℚ ↥E = Module.finrank ℚ F * p ^ (insert i₀ s).card := by
        rw [← Module.finrank_mul_finrank ℚ ↥(Fs s) ↥E, hfr, hfr_step,
          Finset.card_insert_of_notMem hi₀, pow_succ, mul_assoc]
      have hFD_ins : FiniteDimensional ℚ ↥(Fs (insert i₀ s)) := by
        rw [← hE_eq]
        exact hFD_E
      have hfr_ins : Module.finrank ℚ ↥(Fs (insert i₀ s)) =
          Module.finrank ℚ F * p ^ (insert i₀ s).card := by
        rw [← hE_eq]
        exact hfr_E
      refine ⟨hFD_ins, hfr_ins, fun c hc y hy hpy => ?_⟩
      -- Pull `y` back to `yE : E` and examine `τ yE / yE`, a `p`-th root of unity.
      let yE : ↥E := ⟨y, show y ∈ E.restrictScalars ℚ from hE_eq.symm ▸ hy⟩
      let A : K := ⟨∏ i : ι, α i ^ (c i).val,
        prod_mem fun i _ => pow_mem (hF_le s (hαF i)) _⟩
      have hyE_pow : yE ^ p = algebraMap K ↥E A := Subtype.ext hpy
      have hyE0 : yE ≠ 0 := fun h => by
        have h0 : y ^ p = 0 := by
          have : y = 0 := congrArg Subtype.val h
          rw [this, zero_pow hp.ne_zero]
        rw [hpy] at h0
        exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hα0 i)) h0
      have hτy_pow : (τ yE) ^ p = yE ^ p := by
        rw [← map_pow, hyE_pow, τ.commutes]
      have hζE : IsPrimitiveRoot (algebraMap K ↥E ζK) p :=
        hζK.map_of_injective (algebraMap K ↥E).injective
      rcases (eq_zeta_pow_mul_of_pow_eq hp hζE hyE0 hτy_pow).exists with ⟨k, hk⟩
      let bE : ↥E := ⟨b i₀, IntermediateField.mem_adjoin_simple_self K (b i₀)⟩
      have hbE0 : bE ≠ 0 := fun h => hα0 i₀ (by
        rw [← hb i₀, show b i₀ = 0 from congrArg Subtype.val h, zero_pow hp.ne_zero])
      have hτbE : τ bE = algebraMap K ↥E ζK * bE := Subtype.ext hτb
      -- `zE = yE * (bE⁻¹) ^ k.val` is fixed by `τ`, hence lies in `K = Fs s`!
      let zE : ↥E := yE * (bE⁻¹) ^ k.val
      have hτz : τ zE = zE := by
        simp only [zE, map_mul, map_pow, map_inv₀, hk, hτbE, mul_inv_rev, mul_pow]
        have hζ0 : algebraMap K ↥E ζK ≠ 0 := hζE.ne_zero hp.ne_zero
        calc algebraMap K ↥E ζK ^ k.val * yE * (bE⁻¹ ^ k.val * (algebraMap K ↥E ζK)⁻¹ ^ k.val)
            = yE * bE⁻¹ ^ k.val *
                (algebraMap K ↥E ζK ^ k.val * (algebraMap K ↥E ζK ^ k.val)⁻¹) := by
                rw [inv_pow]; ring
          _ = yE * bE⁻¹ ^ k.val := by
              rw [mul_inv_cancel₀ (pow_ne_zero _ hζ0), mul_one]
      -- The fixed field `Efix` of `⟨τ⟩` in `E` equals `⊥` because `τ ≠ 1` and `[E : K] = p`.
      have hτ_ne1 : τ ≠ 1 := fun h1 => by
        have := congrArg (fun σ : ↥E ≃ₐ[K] ↥E => σ bE) h1
        simp only [hτbE, AlgEquiv.one_apply] at this
        have hζ1 : algebraMap K ↥E ζK = 1 :=
          mul_right_cancel₀ hbE0 (this.trans (one_mul bE).symm)
        exact hζE.ne_one hp.one_lt hζ1
      have hτ_pow : ∀ m : ℕ, (τ ^ m) bE = algebraMap K ↥E ζK ^ m * bE := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, τ.commutes, hτbE,
            ← mul_assoc, ← pow_succ]
      let Efix : IntermediateField K ↥E :=
        IntermediateField.fixedField (Subgroup.zpowers τ)
      have hz_mem : zE ∈ Efix := by
        rw [IntermediateField.mem_fixedField_iff]
        rintro _ ⟨m, rfl⟩
        have hfix_zpow : ∀ n : ℤ, (τ ^ n) zE = zE := by
          intro n
          induction n using Int.induction_on with
          | zero => simp
          | succ n ihn => rw [zpow_add_one, AlgEquiv.mul_apply, hτz, ihn]
          | pred n ihn =>
            rw [zpow_sub_one, AlgEquiv.mul_apply]
            have hinv : τ⁻¹ zE = zE := τ.injective (by
              change τ (τ.symm zE) = τ zE
              rw [AlgEquiv.apply_symm_apply, hτz])
            rw [hinv, ihn]
        exact hfix_zpow m
      have hEfix_lt : Efix < ⊤ := lt_of_le_of_ne le_top fun htop => by
        have hb_in : bE ∈ Efix := htop.symm ▸ IntermediateField.mem_top
        rw [IntermediateField.mem_fixedField_iff] at hb_in
        have h1 := hb_in τ ⟨1, zpow_one τ⟩
        rw [hτbE] at h1
        exact hζE.ne_one hp.one_lt (mul_right_cancel₀ hbE0 (h1.trans (one_mul bE).symm))
      have hEfix_bot : Efix = ⊥ :=
        intermediateField_eq_bot_of_prime_finrank hp hfr_step Efix hEfix_lt.ne
      rw [hEfix_bot, IntermediateField.mem_bot] at hz_mem
      rcases hz_mem with ⟨zK, hzK⟩
      -- Compute `(zK * ...)^p` in `Fs s` to apply the induction hypothesis `hind_s`.
      have hci₀ : c i₀ = 0 := hc i₀ (Finset.mem_insert_self i₀ s)
      let c' : ι → ZMod p := fun i => if i = i₀ then -k else c i
      have hc'_s : ∀ i ∈ s, c' i = 0 := fun i hi => by
        have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
        simp [c', hne, hc i (Finset.mem_insert_of_mem hi)]
      let wΩ : Ω := if k = 0 then zK.1 else zK.1 * α i₀
      have hw_mem : wΩ ∈ Fs s := by
        by_cases hk0 : k = 0
        · simp [wΩ, hk0, zK.2]
        · simp only [wΩ, hk0, ↓reduceIte]
          exact mul_mem zK.2 (hF_le s (hαF i₀))
      have hz_pow : zK.1 ^ p = (∏ i : ι, α i ^ (c i).val) * (α i₀)⁻¹ ^ k.val := by
        have h1 : (algebraMap K ↥E zK) ^ p = zE ^ p := by rw [hzK]
        have h2 := congrArg Subtype.val h1
        change zK.1 ^ p = (y * (b i₀)⁻¹ ^ k.val) ^ p at h2
        rw [h2, mul_pow, hpy, ← pow_mul, mul_comm k.val p, pow_mul, inv_pow, hb i₀]
      have hw_pow : wΩ ^ p = ∏ i : ι, α i ^ (c' i).val := by
        have hprod_split : ∀ f : ι → ZMod p,
            (∏ i : ι, α i ^ (f i).val) =
              α i₀ ^ (f i₀).val * ∏ i ∈ Finset.univ.erase i₀, α i ^ (f i).val :=
          fun f => (Finset.mul_prod_erase Finset.univ (fun i => α i ^ (f i).val)
            (Finset.mem_univ i₀)).symm
        have herase_eq : (∏ i ∈ Finset.univ.erase i₀, α i ^ (c' i).val) =
            ∏ i ∈ Finset.univ.erase i₀, α i ^ (c i).val :=
          Finset.prod_congr rfl fun i hi => by simp [c', (Finset.mem_erase.mp hi).1]
        rw [hprod_split c', herase_eq]
        have hc_prod : (∏ i : ι, α i ^ (c i).val) =
            ∏ i ∈ Finset.univ.erase i₀, α i ^ (c i).val := by
          rw [hprod_split c, hci₀, ZMod.val_zero, pow_zero, one_mul]
        by_cases hk0 : k = 0
        · simp [wΩ, c', hk0, hz_pow, hc_prod]
        · have hneg_val : (-k).val = p - k.val := by
            have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h0 =>
              hk0 (ZMod.val_injective p (h0.trans ZMod.val_zero.symm))
            have hk_lt : k.val < p := k.val_lt
            have hcast : ((p - k.val : ℕ) : ZMod p) = -k := by
              rw [Nat.cast_sub hk_lt.le, CharP.cast_eq_zero (ZMod p) p, zero_sub,
                ZMod.natCast_zmod_val]
            rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
          have hk_le : k.val ≤ p := k.val_lt.le
          simp only [wΩ, c', hk0, ↓reduceIte, mul_pow, hz_pow, hc_prod, hneg_val]
          have hpow_cancel : (α i₀)⁻¹ ^ k.val * α i₀ ^ p = α i₀ ^ (p - k.val) := by
            have hsplit : α i₀ ^ p = α i₀ ^ k.val * α i₀ ^ (p - k.val) := by
              rw [← pow_add, Nat.add_sub_of_le hk_le]
            rw [hsplit, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (hα0 i₀)), one_mul]
          rw [mul_assoc, hpow_cancel, mul_comm]
      have hc'0 : c' = 0 := hind_s c' hc'_s wΩ hw_mem hw_pow
      funext i
      by_cases hii : i = i₀
      · rw [hii, hci₀]; rfl
      · have := congrFun hc'0 i
        simpa [c', hii] using this
  have hFs_univ : Fs Finset.univ = IntermediateField.adjoin ℚ ((F : Set Ω) ∪ Set.range b) := by
    simp [Fs]
  rcases hstep Finset.univ with ⟨hFD, hfr, _⟩
  rw [Finset.card_univ] at hfr
  rw [hFs_univ] at hFD hfr
  exact ⟨hFD, hfr⟩

/-- Universal `p`-primary Galois lifting lemma: for every prime `p`, every tower `F₁ ≤ F₂` of
finite Galois extensions of `ℚ` inside `AlgebraicClosure ℚ`, and every `g₁ : F₁ ≃ₐ[ℚ] F₁` of
order `p ^ e₁`, there exist `e₂ ≥ e₁` and `g₂ : F₂ ≃ₐ[ℚ] F₂` restricting to `g₁` on `F₁` with
`orderOf g₂ = p ^ e₂`. -/
theorem galois_pPrimary_lift (p : ℕ) (hp : p.Prime)
    (F₁ F₂ : IntermediateField ℚ (AlgebraicClosure ℚ))
    [FiniteDimensional ℚ F₁] [FiniteDimensional ℚ F₂] [IsGalois ℚ F₁] [IsGalois ℚ F₂]
    (hle : F₁ ≤ F₂) (g₁ : F₁ ≃ₐ[ℚ] F₁) (e₁ : ℕ) (hg₁ : orderOf g₁ = p ^ e₁) :
    ∃ (e₂ : ℕ) (g₂ : F₂ ≃ₐ[ℚ] F₂), e₁ ≤ e₂ ∧
      (∀ x : F₁, (g₂ ⟨x.1, hle x.2⟩).1 = (g₁ x).1) ∧
      orderOf g₂ = p ^ e₂ := by
  let F₁' : IntermediateField ℚ F₂ :=
    { carrier := {y : F₂ | y.1 ∈ F₁}
      algebraMap_mem' := fun q => F₁.algebraMap_mem q
      zero_mem' := F₁.zero_mem
      one_mem' := F₁.one_mem
      add_mem' := fun {_ _} ha hb => F₁.add_mem ha hb
      mul_mem' := fun {_ _} ha hb => F₁.mul_mem ha hb
      inv_mem' := fun {_} ha => F₁.inv_mem ha }
  let eF : ↥F₁' ≃ₐ[ℚ] ↥F₁ :=
    { toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hF₁'_gal : IsGalois ℚ ↥F₁' := IsGalois.of_algEquiv eF.symm
  have : Normal ℚ ↥F₁' := hF₁'_gal.to_normal
  let res : (F₂ ≃ₐ[ℚ] F₂) →* (F₁ ≃ₐ[ℚ] F₁) :=
    { toFun := fun σ => (eF.symm.trans (AlgEquiv.restrictNormalHom F₁' σ)).trans eF
      map_one' := AlgEquiv.ext fun x => by
        change eF ((AlgEquiv.restrictNormalHom F₁' 1) (eF.symm x)) = x
        rw [map_one, AlgEquiv.one_apply, eF.apply_symm_apply]
      map_mul' := fun σ τ => AlgEquiv.ext fun x => by
        change eF ((AlgEquiv.restrictNormalHom F₁' (σ * τ)) (eF.symm x)) =
          eF ((AlgEquiv.restrictNormalHom F₁' σ)
            (eF.symm (eF ((AlgEquiv.restrictNormalHom F₁' τ) (eF.symm x)))))
        rw [AlgEquiv.symm_apply_apply, map_mul, AlgEquiv.mul_apply] }
  have hres_apply : ∀ (σ : F₂ ≃ₐ[ℚ] F₂) (x : F₁),
      (res σ x).1 = (σ ⟨x.1, hle x.2⟩).1 := fun σ x => by
    have hc := AlgEquiv.restrictNormal_commutes σ F₁' (eF.symm x)
    exact congrArg Subtype.val hc
  rcases AlgEquiv.restrictNormalHom_surjective (F := ℚ) (E := F₂)
    ((eF.trans g₁).trans eF.symm) with ⟨σ₀, hσ₀⟩
  have hres_σ₀ : res σ₀ = g₁ := by
    ext x
    change (eF ((AlgEquiv.restrictNormalHom F₁' σ₀) (eF.symm x))).1 = (g₁ x).1
    rw [hσ₀]
    simp
  rcases (finite_group_unique_qPrimary_part p hp σ₀).exists with ⟨g₂, ⟨mz, hmz⟩, ⟨e₂, he₂⟩, hcop⟩
  have hres_g₂ : res g₂ = g₁ := by
    have hg₂_ok : res g₂ ∈ Subgroup.zpowers g₁ ∧
        (∃ b : ℕ, orderOf (res g₂) = p ^ b) ∧
        Nat.Coprime (orderOf (res g₂ * g₁⁻¹)) p := by
      refine ⟨⟨mz, by
        have hmz' : σ₀ ^ mz = g₂ := hmz
        rw [← hres_σ₀, ← hmz', map_zpow]⟩, ?_, ?_⟩
      · rcases (Nat.dvd_prime_pow hp).mp (he₂ ▸ orderOf_map_dvd res g₂) with ⟨b, _, hb⟩
        exact ⟨b, hb⟩
      · rw [← hres_σ₀, ← map_inv, ← map_mul]
        exact Nat.Coprime.coprime_dvd_left (orderOf_map_dvd res (g₂ * σ₀⁻¹)) hcop
    have hg₁_ok : g₁ ∈ Subgroup.zpowers g₁ ∧
        (∃ b : ℕ, orderOf g₁ = p ^ b) ∧
        Nat.Coprime (orderOf (g₁ * g₁⁻¹)) p :=
      ⟨⟨1, zpow_one g₁⟩, ⟨e₁, hg₁⟩, by simp⟩
    exact (finite_group_unique_qPrimary_part p hp g₁).unique hg₂_ok hg₁_ok
  have hle_e : e₁ ≤ e₂ := by
    have hd : p ^ e₁ ∣ p ^ e₂ := by
      rw [← hg₁, ← hres_g₂, ← he₂]
      exact orderOf_map_dvd res g₂
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hd
  exact ⟨e₂, g₂, hle_e, fun x => (hres_apply g₂ x).symm.trans (by rw [hres_g₂]), he₂⟩

/-- Canonical `Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ)`, `IsAlgClosure ℚ (AlgebraicClosure ℚ)`,
and `IsGalois ℚ (AlgebraicClosure ℚ)` for the standard `ℚ`-algebra structure. -/
private lemma isAlgebraic_algClosureRat : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) :=
  ⟨fun x => by
    rcases (@AlgebraicClosure.isAlgebraic ℚ _).isAlgebraic x with ⟨P, hP0, hPx⟩
    refine ⟨P, hP0, ?_⟩
    rw [Polynomial.aeval_def] at hPx ⊢
    have hcomp : algebraMap ℚ (AlgebraicClosure ℚ) =
        @algebraMap ℚ (AlgebraicClosure ℚ) _ _ (@AlgebraicClosure.instAlgebra ℚ _ ℚ _ _) :=
      RingHom.ext_rat _ _
    rwa [hcomp]⟩

private lemma isAlgClosure_algClosureRat : IsAlgClosure ℚ (AlgebraicClosure ℚ) :=
  { isAlgClosed := AlgebraicClosure.isAlgClosed ℚ
    isAlgebraic := isAlgebraic_algClosureRat }

private lemma isGalois_algClosureRat : IsGalois ℚ (AlgebraicClosure ℚ) :=
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := isAlgClosure_algClosureRat
  isGalois_of_perfect_closure ℚ (AlgebraicClosure ℚ)

set_option maxHeartbeats 800000 in
/-- Twisted regular Kummer wreath-product normalizer-collapse and branching theorem: let `p` be a
prime, let `F` be a finite Galois extension of `ℚ` inside `AlgebraicClosure ℚ` containing a
primitive `p`-th root of unity `ζ`, and let `g : F ≃ₐ[ℚ] F` have order `p ^ e` and fix `ζ`. Then
there exist a finite Galois extension `E` of `ℚ` inside `AlgebraicClosure ℚ` with `F ≤ E` and two
automorphisms `g_ram, g_split : E ≃ₐ[ℚ] E` both restricting to `g` on `F` such that:
1. `Module.finrank ℚ E = Module.finrank ℚ F * p ^ Module.finrank ℚ F`;
2. `orderOf g_ram = p ^ (e + 1)`, and every `hLft : E ≃ₐ[ℚ] E` normalizing `Subgroup.zpowers g_ram`
   (in particular every `hLft` centralizing `g_ram`) restricts on `F` into `Subgroup.zpowers g`;
3. `orderOf g_split = p ^ e`. -/
theorem kummer_wreath_normalizer_collapse (p : ℕ) (hp : p.Prime)
    (F : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ F] [IsGalois ℚ F]
    {ζ : AlgebraicClosure ℚ} (hζF : ζ ∈ F) (hζ_pow : ζ ^ p = 1) (hζ_ne : ζ ≠ 1)
    (g : F ≃ₐ[ℚ] F) (e : ℕ) (hord : orderOf g = p ^ e)
    (hgζ : g ⟨ζ, hζF⟩ = ⟨ζ, hζF⟩) :
    ∃ (E : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : FiniteDimensional ℚ E)
      (_ : IsGalois ℚ E) (g_ram g_split : E ≃ₐ[ℚ] E),
      ∃ hFE : F ≤ E,
        Module.finrank ℚ E = Module.finrank ℚ F * p ^ Module.finrank ℚ F ∧
        (∀ x : F, (g_ram ⟨x.1, hFE x.2⟩).1 = (g x).1) ∧
        (∀ x : F, (g_split ⟨x.1, hFE x.2⟩).1 = (g x).1) ∧
        orderOf g_ram = p ^ (e + 1) ∧
        orderOf g_split = p ^ e ∧
        ∀ hLft : E ≃ₐ[ℚ] E,
          hLft ∈ Subgroup.normalizer (Subgroup.zpowers g_ram : Set (E ≃ₐ[ℚ] E)) →
          ∃ m : ℤ, ∀ x : F, (hLft ⟨x.1, hFE x.2⟩).1 = ((g ^ m) x).1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hζ : IsPrimitiveRoot ζ p := (IsPrimitiveRoot.iff_def ζ p).mpr ⟨hζ_pow, fun l hl => by
    have hord_ζ : orderOf ζ = p := by
      rcases (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hζ_pow)) with h1 | hpeq
      · exact False.elim (hζ_ne (orderOf_eq_one_iff.mp h1))
      · exact hpeq
    exact hord_ζ ▸ orderOf_dvd_of_pow_eq_one hl⟩
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := isAlgClosure_algClosureRat
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := isAlgebraic_algClosureRat
  have : IsGalois ℚ (AlgebraicClosure ℚ) := isGalois_algClosureRat
  let Ω := AlgebraicClosure ℚ
  have : IsGalois ℚ Ω := isGalois_algClosureRat
  let G := (F ≃ₐ[ℚ] F)
  have hcardG : Fintype.card G = Module.finrank ℚ F :=
    (Nat.card_eq_fintype_card (α := G)).symm.trans (IsGalois.card_aut_eq_finrank ℚ F)
  -- Step 1: Pick a Galois-orbit `𝔽_p`-basis `{γ α}` in `Fˣ / (Fˣ)^p` and `p`-th roots `b γ`.
  rcases exists_galois_orbit_kummer_indep p hp F with ⟨αF, hαF0, hindepF⟩
  let α : G → Ω := fun γ => (γ αF).1
  have hαF : ∀ γ : G, α γ ∈ F := fun γ => (γ αF).2
  have hα0 : ∀ γ : G, α γ ≠ 0 := fun γ h =>
    hαF0 (γ.injective ((Subtype.ext h).trans (map_zero γ).symm))
  have hex_root : ∀ γ : G, ∃ r : Ω, r ^ p = α γ := fun γ => by
    have hd : (Polynomial.X ^ p - Polynomial.C (α γ)).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C hp.pos (α γ)]
      exact Nat.cast_ne_zero.mpr hp.ne_zero
    rcases IsAlgClosed.exists_root _ hd with ⟨r, hr⟩
    exact ⟨r, sub_eq_zero.mp (by simpa [Polynomial.IsRoot.def] using hr)⟩
  let b : G → Ω := fun γ => (Nonempty.some (nonempty_subtype.mpr (hex_root γ))).1
  have hb : ∀ γ : G, b γ ^ p = α γ := fun γ =>
    (Nonempty.some (nonempty_subtype.mpr (hex_root γ))).2
  have hb0 : ∀ γ : G, b γ ≠ 0 := fun γ h =>
    hα0 γ (by rw [← hb γ, h, zero_pow hp.ne_zero])
  -- Step 2: Form `E = ℚ(F, {b γ}_{γ : G})`, compute `[E : ℚ] = [F : ℚ] * p^[F : ℚ]`, and show
  -- `IsGalois ℚ E` by stability under `Gal(AlgebraicClosure ℚ / ℚ)`.
  let E : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ ((F : Set Ω) ∪ Set.range b)
  have hFE : F ≤ E := fun x hx => IntermediateField.subset_adjoin ℚ _ (Or.inl hx)
  have hbE : ∀ γ : G, b γ ∈ E := fun γ =>
    IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨γ, rfl⟩)
  have hindepΩ : ∀ (c : G → ZMod p), ∀ y ∈ F,
      y ^ p = (∏ γ : G, α γ ^ (c γ).val) → c = 0 := fun c y hy h =>
    hindepF c ⟨y, hy⟩ (Subtype.ext (by simpa [α] using h))
  rcases kummer_multi_step_finrank hp F hζF hζ α b hαF hα0 hb hindepΩ with ⟨hFD_E, hfr_E⟩
  rw [hcardG] at hfr_E
  have : FiniteDimensional ℚ E := hFD_E
  have : Normal ℚ F := IsGalois.to_normal
  have hE_stab : ∀ σ : Ω ≃ₐ[ℚ] Ω, ∀ x ∈ E, σ x ∈ E := by
    intro σ
    let h : G := AlgEquiv.restrictNormalHom F σ
    let Eσ : IntermediateField ℚ Ω :=
      { carrier := {x : Ω | σ x ∈ E}
        algebraMap_mem' := fun q => by
          change σ (algebraMap ℚ Ω q) ∈ E; rw [σ.commutes]; exact E.algebraMap_mem q
        zero_mem' := by change σ 0 ∈ E; rw [map_zero]; exact E.zero_mem
        one_mem' := by change σ 1 ∈ E; rw [map_one]; exact E.one_mem
        add_mem' := fun {_ _} ha hb => by
          change σ (_ + _) ∈ E; rw [map_add]; exact E.add_mem ha hb
        mul_mem' := fun {_ _} ha hb => by
          change σ (_ * _) ∈ E; rw [map_mul]; exact E.mul_mem ha hb
        inv_mem' := fun {_} ha => by
          change σ (_⁻¹) ∈ E; rw [map_inv₀]; exact E.inv_mem ha }
    have hle : E ≤ Eσ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro x (hxF | ⟨γ, rfl⟩)
      · have hc : σ x = (h ⟨x, hxF⟩).1 :=
          (AlgEquiv.restrictNormal_commutes σ F ⟨x, hxF⟩).symm
        change σ x ∈ E
        rw [hc]
        exact hFE (h ⟨x, hxF⟩).2
      · change σ (b γ) ∈ E
        have hpow : (σ (b γ)) ^ p = (b (h * γ)) ^ p := by
          rw [← map_pow, hb γ, hb (h * γ)]
          exact (AlgEquiv.restrictNormal_commutes σ F (γ αF)).symm
        rcases (eq_zeta_pow_mul_of_pow_eq hp hζ (hb0 (h * γ)) hpow).exists with ⟨k, hk⟩
        rw [hk]
        exact mul_mem (pow_mem (hFE hζF) _) (hbE (h * γ))
    exact fun x hx => hle hx
  have hE_gal : IsGalois ℚ E :=
    (InfiniteGalois.normal_iff_isGalois E).mp ⟨fun n hn τ => by
      rw [IntermediateField.mem_fixingSubgroup_iff] at hn ⊢
      intro x hx
      change τ (n (τ.symm x)) = x
      rw [hn (τ.symm x) (hE_stab τ.symm x hx), AlgEquiv.apply_symm_apply]⟩
  have : IsGalois ℚ E := hE_gal
  -- Step 3: Set up restriction `res : Gal(E/ℚ) →* G`, kernel isomorphism `Φ : ker ≃* (G → ZMod p)`,
  -- and cyclotomic character `χ : G → ZMod p` (`χ h ≠ 0`, `χ g = 1`).
  let F' : IntermediateField ℚ E :=
    { carrier := {y : E | y.1 ∈ F}
      algebraMap_mem' := fun q => F.algebraMap_mem q
      zero_mem' := F.zero_mem
      one_mem' := F.one_mem
      add_mem' := fun {_ _} ha hb => F.add_mem ha hb
      mul_mem' := fun {_ _} ha hb => F.mul_mem ha hb
      inv_mem' := fun {_} ha => F.inv_mem ha }
  let eFF' : ↥F' ≃ₐ[ℚ] ↥F :=
    { toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun x => ⟨⟨x.1, hFE x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hF'_gal : IsGalois ℚ ↥F' := IsGalois.of_algEquiv eFF'.symm
  have : Normal ℚ ↥F' := hF'_gal.to_normal
  let res : (E ≃ₐ[ℚ] E) →* G :=
    { toFun := fun σ => (eFF'.symm.trans (AlgEquiv.restrictNormalHom F' σ)).trans eFF'
      map_one' := AlgEquiv.ext fun x => by
        change eFF' ((AlgEquiv.restrictNormalHom F' 1) (eFF'.symm x)) = x
        rw [map_one, AlgEquiv.one_apply, eFF'.apply_symm_apply]
      map_mul' := fun σ τ => AlgEquiv.ext fun x => by
        change eFF' ((AlgEquiv.restrictNormalHom F' (σ * τ)) (eFF'.symm x)) =
          eFF' ((AlgEquiv.restrictNormalHom F' σ)
            (eFF'.symm (eFF' ((AlgEquiv.restrictNormalHom F' τ) (eFF'.symm x)))))
        rw [AlgEquiv.symm_apply_apply, map_mul, AlgEquiv.mul_apply] }
  have hres_val : ∀ (σ : E ≃ₐ[ℚ] E) (x : F), (σ ⟨x.1, hFE x.2⟩).1 = (res σ x).1 :=
    fun σ x => (congrArg Subtype.val (AlgEquiv.restrictNormal_commutes σ F' (eFF'.symm x))).symm
  have hres_surj : Function.Surjective res := fun h => by
    rcases AlgEquiv.restrictNormalHom_surjective (F := ℚ) (E := E)
      ((eFF'.trans h).trans eFF'.symm) with ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    ext x
    change (eFF' ((AlgEquiv.restrictNormalHom F' σ) (eFF'.symm x))).1 = (h x).1
    rw [hσ]
    simp
  have hmem_ker_iff : ∀ σ : E ≃ₐ[ℚ] E,
      σ ∈ res.ker ↔ ∀ (x : Ω) (hx : x ∈ F), (σ ⟨x, hFE hx⟩).1 = x := by
    intro σ
    rw [MonoidHom.mem_ker]
    refine ⟨fun h x hx => ?_, fun h => ?_⟩
    · rw [hres_val σ ⟨x, hx⟩, h, AlgEquiv.one_apply]
    · ext ⟨x, hx⟩
      exact (hres_val σ ⟨x, hx⟩).symm.trans (h x hx)
  -- Kernel coordinate map `Φ : res.ker → (G → ZMod p)`.
  have hker_root : ∀ (a : ↥res.ker) (γ : G),
      ∃! k : ZMod p, (a.1 ⟨b γ, hbE γ⟩).1 = ζ ^ k.val * b γ := by
    intro a γ
    refine eq_zeta_pow_mul_of_pow_eq hp hζ (hb0 γ) ?_
    have h1 : (a.1 ⟨b γ, hbE γ⟩).1 ^ p = (a.1 ⟨α γ, hFE (hαF γ)⟩).1 := by
      change ((a.1 ⟨b γ, hbE γ⟩) ^ p).1 = _
      rw [← map_pow]
      have hbp : (⟨b γ, hbE γ⟩ : E) ^ p = ⟨α γ, hFE (hαF γ)⟩ := Subtype.ext (hb γ)
      rw [hbp]
    change (a.1 ⟨b γ, hbE γ⟩).1 ^ p = b γ ^ p
    rw [h1, (hmem_ker_iff a.1).mp a.2 (α γ) (hαF γ), hb γ]
  let phiObj : ↥res.ker → G → ZMod p := fun a γ =>
    (Nonempty.some (nonempty_subtype.mpr (hker_root a γ).exists)).1
  have hphi_spec : ∀ (a : ↥res.ker) (γ : G),
      (a.1 ⟨b γ, hbE γ⟩).1 = ζ ^ (phiObj a γ).val * b γ := fun a γ =>
    (Nonempty.some (nonempty_subtype.mpr (hker_root a γ).exists)).2
  have hphi_eq : ∀ (a : ↥res.ker) (γ : G) (k : ZMod p),
      (a.1 ⟨b γ, hbE γ⟩).1 = ζ ^ k.val * b γ → phiObj a γ = k := fun a γ k hk =>
    (hker_root a γ).unique (hphi_spec a γ) hk
  have hζ_pow_mod : ∀ m : ℕ, ζ ^ m = ζ ^ (m : ZMod p).val := fun m => by
    conv_lhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    rw [ZMod.val_natCast]
  have hphi_one : phiObj 1 = 0 := by
    funext γ
    refine hphi_eq 1 γ 0 ?_
    change ((1 : E ≃ₐ[ℚ] E) ⟨b γ, hbE γ⟩).1 = ζ ^ (0 : ZMod p).val * b γ
    rw [AlgEquiv.one_apply, ZMod.val_zero, pow_zero, one_mul]
  have hphi_mul : ∀ a₁ a₂ : ↥res.ker, phiObj (a₁ * a₂) = phiObj a₁ + phiObj a₂ := by
    intro a₁ a₂
    funext γ
    refine hphi_eq (a₁ * a₂) γ (phiObj a₁ γ + phiObj a₂ γ) ?_
    have ha₂ : a₂.1 ⟨b γ, hbE γ⟩ =
        ⟨ζ, hFE hζF⟩ ^ (phiObj a₂ γ).val * ⟨b γ, hbE γ⟩ := Subtype.ext (hphi_spec a₂ γ)
    have ha₁ζ : a₁.1 ⟨ζ, hFE hζF⟩ = ⟨ζ, hFE hζF⟩ :=
      Subtype.ext ((hmem_ker_iff a₁.1).mp a₁.2 ζ hζF)
    change (a₁.1 (a₂.1 ⟨b γ, hbE γ⟩)).1 = _
    rw [ha₂, map_mul, map_pow, ha₁ζ]
    change ζ ^ (phiObj a₂ γ).val * (a₁.1 ⟨b γ, hbE γ⟩).1 = _
    rw [hphi_spec a₁ γ, ← mul_assoc, ← pow_add, hζ_pow_mod, Nat.cast_add,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_comm (phiObj a₂ γ)]
  have hphi_inj : Function.Injective phiObj := by
    intro a₁ a₂ heq
    have hdiff : phiObj (a₁ * a₂⁻¹) = 0 := by
      have := hphi_mul (a₁ * a₂⁻¹) a₂
      rw [inv_mul_cancel_right, heq] at this
      exact add_right_cancel (this.symm.trans (zero_add _).symm)
    suffices h1 : a₁ * a₂⁻¹ = 1 from mul_inv_eq_one.mp h1
    apply Subtype.ext
    let σ := (a₁ * a₂⁻¹).1
    let Efix : IntermediateField ℚ Ω :=
      { carrier := {x : Ω | ∃ hx : x ∈ E, (σ ⟨x, hx⟩).1 = x}
        algebraMap_mem' := fun q => ⟨E.algebraMap_mem q, congrArg Subtype.val (σ.commutes q)⟩
        zero_mem' := ⟨E.zero_mem, congrArg Subtype.val (map_zero σ)⟩
        one_mem' := ⟨E.one_mem, congrArg Subtype.val (map_one σ)⟩
        add_mem' := fun {_ _} ⟨ha, ea⟩ ⟨hb', eb⟩ => ⟨E.add_mem ha hb', by
          change (σ (⟨_, ha⟩ + ⟨_, hb'⟩)).1 = _; rw [map_add]; exact congrArg₂ (· + ·) ea eb⟩
        mul_mem' := fun {_ _} ⟨ha, ea⟩ ⟨hb', eb⟩ => ⟨E.mul_mem ha hb', by
          change (σ (⟨_, ha⟩ * ⟨_, hb'⟩)).1 = _; rw [map_mul]; exact congrArg₂ (· * ·) ea eb⟩
        inv_mem' := fun {_} ⟨ha, ea⟩ => ⟨E.inv_mem ha, by
          change (σ (⟨_, ha⟩⁻¹)).1 = _; rw [map_inv₀]; exact congrArg Inv.inv ea⟩ }
    have hle : E ≤ Efix := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rcases hx with hxF | ⟨γ, hγx⟩
      · exact ⟨hFE hxF, (hmem_ker_iff σ).mp (a₁ * a₂⁻¹).2 x hxF⟩
      · rw [← hγx]
        refine ⟨hbE γ, ?_⟩
        have hs := hphi_spec (a₁ * a₂⁻¹) γ
        rw [hdiff, Pi.zero_apply, ZMod.val_zero, pow_zero, one_mul] at hs
        exact hs
    exact AlgEquiv.ext fun y => Subtype.ext (hle y.2).2
  have hcard_ker : Fintype.card ↥res.ker = Fintype.card (G → ZMod p) := by
    have hcardE : Fintype.card (E ≃ₐ[ℚ] E) = Fintype.card G * p ^ Fintype.card G := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ E, hfr_E, hcardG]
    have hlag : Fintype.card (E ≃ₐ[ℚ] E) =
        Fintype.card ↥res.ker * Fintype.card ((E ≃ₐ[ℚ] E) ⧸ res.ker) := by
      have h0 := Subgroup.card_eq_card_quotient_mul_card_subgroup res.ker
      simp only [Nat.card_eq_fintype_card] at h0
      rw [h0, mul_comm]
    have hquot : Fintype.card ((E ≃ₐ[ℚ] E) ⧸ res.ker) = Fintype.card G :=
      Fintype.card_congr (QuotientGroup.quotientKerEquivOfSurjective res hres_surj).toEquiv
    rw [hquot, hcardE] at hlag
    have hk : Fintype.card ↥res.ker = p ^ Fintype.card G :=
      mul_right_cancel₀ Fintype.card_ne_zero (by rw [← hlag, mul_comm])
    rw [hk, Fintype.card_fun, ZMod.card p]
  have hphi_surj : Function.Surjective phiObj :=
    ((Fintype.bijective_iff_injective_and_card phiObj).mpr ⟨hphi_inj, hcard_ker⟩).2
  -- Cyclotomic character `χ : G → ZMod p` with `χ h ≠ 0` and `χ g = 1`, and conjugation formula.
  have hchi_ex : ∀ h : G, ∃ k : ZMod p, k ≠ 0 ∧ (h ⟨ζ, hζF⟩).1 = ζ ^ k.val := by
    intro h
    have hpow : (h ⟨ζ, hζF⟩).1 ^ p = (1 : Ω) ^ p := by
      change ((h ⟨ζ, hζF⟩) ^ p).1 = (1 : Ω) ^ p
      rw [← map_pow, show (⟨ζ, hζF⟩ : F) ^ p = 1 from Subtype.ext hζ.pow_eq_one, map_one, one_pow]
      rfl
    rcases (eq_zeta_pow_mul_of_pow_eq hp hζ one_ne_zero hpow).exists with ⟨k, hk⟩
    rw [mul_one] at hk
    refine ⟨k, fun hk0 => ?_, hk⟩
    rw [hk0, ZMod.val_zero, pow_zero] at hk
    have h1 : h ⟨ζ, hζF⟩ = 1 := Subtype.ext hk
    have hζ1 : (⟨ζ, hζF⟩ : F) = 1 := h.injective (h1.trans (map_one h).symm)
    exact hζ.ne_one hp.one_lt (congrArg Subtype.val hζ1)
  have hphi_conj : ∀ (hLft : E ≃ₐ[ℚ] E) (a : ↥res.ker) (γ : G) (c : ZMod p),
      ((res hLft) ⟨ζ, hζF⟩).1 = ζ ^ c.val →
      phiObj ⟨hLft * a.1 * hLft⁻¹, res.normal_ker.conj_mem a.1 a.2 hLft⟩ (res hLft * γ) =
        c * phiObj a γ := by
    intro hLft a γ c hc
    set h := res hLft
    have hpow_b : (hLft ⟨b γ, hbE γ⟩).1 ^ p = (b (h * γ)) ^ p := by
      have h1 : (hLft ⟨b γ, hbE γ⟩).1 ^ p = (hLft ⟨α γ, hFE (hαF γ)⟩).1 := by
        change ((hLft ⟨b γ, hbE γ⟩) ^ p).1 = _
        rw [← map_pow]
        have hbp : (⟨b γ, hbE γ⟩ : E) ^ p = ⟨α γ, hFE (hαF γ)⟩ := Subtype.ext (hb γ)
        rw [hbp]
      rw [h1, hres_val hLft (γ αF), hb (h * γ)]
      rfl
    rcases (eq_zeta_pow_mul_of_pow_eq hp hζ (hb0 (h * γ)) hpow_b).exists with ⟨t, ht⟩
    let ζE : E := ⟨ζ, hFE hζF⟩
    have hζE0 : ζE ≠ 0 := fun h0 => hζ.ne_zero hp.ne_zero (congrArg Subtype.val h0)
    have hht : hLft ⟨b γ, hbE γ⟩ = ζE ^ t.val * ⟨b (h * γ), hbE (h * γ)⟩ := Subtype.ext ht
    have hinv_b : hLft⁻¹ ⟨b (h * γ), hbE (h * γ)⟩ =
        hLft⁻¹ ((ζE ^ t.val)⁻¹) * ⟨b γ, hbE γ⟩ := by
      apply hLft.injective
      change hLft (hLft.symm _) = hLft (hLft.symm _ * _)
      rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, hht,
        inv_mul_cancel_left₀ (pow_ne_zero _ hζE0)]
    have huF : (hLft⁻¹ ((ζE ^ t.val)⁻¹)).1 ∈ F := by
      have h1 : (ζE ^ t.val)⁻¹ = ⟨(ζ ^ t.val)⁻¹, hFE (inv_mem (pow_mem hζF _))⟩ := rfl
      rw [h1, hres_val hLft⁻¹ ⟨(ζ ^ t.val)⁻¹, inv_mem (pow_mem hζF _)⟩]
      exact ((res hLft⁻¹) _).2
    have ha_u : a.1 (hLft⁻¹ ((ζE ^ t.val)⁻¹)) = hLft⁻¹ ((ζE ^ t.val)⁻¹) :=
      Subtype.ext ((hmem_ker_iff a.1).mp a.2 _ huF)
    have ha_b : a.1 ⟨b γ, hbE γ⟩ = ζE ^ (phiObj a γ).val * ⟨b γ, hbE γ⟩ :=
      Subtype.ext (hphi_spec a γ)
    have hh_ζ : hLft ζE = ζE ^ c.val :=
      Subtype.ext ((hres_val hLft ⟨ζ, hζF⟩).trans hc)
    refine hphi_eq ⟨hLft * a.1 * hLft⁻¹, res.normal_ker.conj_mem a.1 a.2 hLft⟩ (h * γ)
      (c * phiObj a γ) ?_
    have hcalc : (hLft * a.1 * hLft⁻¹) ⟨b (h * γ), hbE (h * γ)⟩ =
        ζE ^ (c * phiObj a γ).val * ⟨b (h * γ), hbE (h * γ)⟩ := by
      change hLft (a.1 (hLft⁻¹ ⟨b (h * γ), hbE (h * γ)⟩)) = _
      rw [hinv_b, map_mul, ha_u, ha_b, map_mul, map_mul, map_pow,
        show hLft (hLft⁻¹ (ζE ^ t.val)⁻¹) = (ζE ^ t.val)⁻¹ from hLft.apply_symm_apply _,
        hh_ζ, hht, ← pow_mul]
      have hζ_mod : ζE ^ (c.val * (phiObj a γ).val) = ζE ^ (c * phiObj a γ).val := by
        apply Subtype.ext
        change ζ ^ (c.val * (phiObj a γ).val) = ζ ^ (c * phiObj a γ).val
        rw [hζ_pow_mod, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [hζ_mod]
      calc (ζE ^ t.val)⁻¹ * (ζE ^ (c * phiObj a γ).val * (ζE ^ t.val * ⟨b (h * γ), hbE (h * γ)⟩))
          = ((ζE ^ t.val)⁻¹ * ζE ^ t.val) * ζE ^ (c * phiObj a γ).val *
              ⟨b (h * γ), hbE (h * γ)⟩ := by ring
        _ = ζE ^ (c * phiObj a γ).val * ⟨b (h * γ), hbE (h * γ)⟩ := by
            rw [inv_mul_cancel₀ (pow_ne_zero _ hζE0), one_mul]
    exact congrArg Subtype.val hcalc
  have hphi_zpow : ∀ (a : ↥res.ker) (m : ℤ) (γ : G),
      phiObj (a ^ m) γ = (m : ZMod p) * phiObj a γ := by
    intro a m
    induction m using Int.induction_on with
    | zero => intro γ; simp [hphi_one]
    | succ n ih =>
      intro γ
      rw [zpow_add_one, hphi_mul, Pi.add_apply, ih γ, Int.cast_add, Int.cast_one, add_mul, one_mul]
    | pred n ih =>
      intro γ
      have h1 := congrFun (hphi_mul (a ^ (-(n : ℤ) - 1)) a) γ
      have hmul : a ^ (-(n : ℤ) - 1) * a = a ^ (-(n : ℤ)) := by
        rw [← zpow_add_one, sub_add_cancel]
      rw [hmul, Pi.add_apply, ih γ] at h1
      rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul]
      exact eq_sub_of_add_eq h1.symm
  -- Step 4: Lift `g` to `gLft` and compute `phiObj ⟨(a * gLft)^(p^e), _⟩` as a right-coset trace.
  rcases hres_surj g with ⟨gLft, hgLft⟩
  have hgζ1 : ((res gLft) ⟨ζ, hζF⟩).1 = ζ ^ (1 : ZMod p).val := by
    have : Fact (1 < p) := ⟨hp.one_lt⟩
    rw [hgLft, hgζ, ZMod.val_one, pow_one]
  have hgp_ker : gLft ^ (p ^ e) ∈ res.ker := by
    rw [MonoidHom.mem_ker, map_pow, hgLft, ← hord, pow_orderOf_eq_one]
  set w₀ : G → ZMod p := phiObj ⟨gLft ^ (p ^ e), hgp_ker⟩
  have hw₀_inv : ∀ γ : G, w₀ (g * γ) = w₀ γ := by
    intro γ
    have hc := hphi_conj gLft ⟨gLft ^ (p ^ e), hgp_ker⟩ γ 1 hgζ1
    have hcomm : gLft * gLft ^ (p ^ e) * gLft⁻¹ = gLft ^ (p ^ e) := by group
    simp only [one_mul, hgLft] at hc
    have heq : (⟨gLft * gLft ^ (p ^ e) * gLft⁻¹,
        res.normal_ker.conj_mem _ hgp_ker gLft⟩ : ↥res.ker) = ⟨gLft ^ (p ^ e), hgp_ker⟩ :=
      Subtype.ext hcomm
    rw [heq] at hc
    exact hc
  have hw₀_coset : ∀ γ₁ γ₂ : G, γ₁ * γ₂⁻¹ ∈ Subgroup.zpowers g → w₀ γ₁ = w₀ γ₂ := by
    rintro γ₁ γ₂ ⟨m, hm⟩
    have hm' : g ^ m = γ₁ * γ₂⁻¹ := hm
    have hγ₁ : γ₁ = g ^ m * γ₂ := by rw [hm', inv_mul_cancel_right]
    rw [hγ₁]
    clear hγ₁ hm' hm
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [add_comm (n : ℤ) 1, zpow_one_add, mul_assoc, hw₀_inv, ih]
    | pred n ih =>
      have := hw₀_inv (g ^ (-(n : ℤ) - 1) * γ₂)
      rw [← mul_assoc, show g * g ^ (-(n : ℤ) - 1) = g ^ (-(n : ℤ)) by
        rw [← zpow_one_add]; congr 1; omega] at this
      exact this.symm.trans ih
  have htrace : ∀ (a : ↥res.ker),
      ∃ hk : (a.1 * gLft) ^ (p ^ e) ∈ res.ker,
        ∀ γ : G, phiObj ⟨(a.1 * gLft) ^ (p ^ e), hk⟩ γ =
          (∑ j ∈ Finset.range (p ^ e), phiObj a ((g⁻¹) ^ j * γ)) + w₀ γ := by
    intro a
    have hpow_fac : ∀ n : ℕ, ∃ an : ↥res.ker,
        (a.1 * gLft) ^ n = an.1 * gLft ^ n ∧
        ∀ γ : G, phiObj an γ = ∑ j ∈ Finset.range n, phiObj a ((g⁻¹) ^ j * γ) := by
      intro n
      induction n with
      | zero => exact ⟨1, by simp, fun _ => by simp [hphi_one]⟩
      | succ n ih =>
        rcases ih with ⟨an, han, hpan⟩
        let cn : ↥res.ker := ⟨gLft * an.1 * gLft⁻¹, res.normal_ker.conj_mem an.1 an.2 gLft⟩
        refine ⟨a * cn, ?_, fun γ => ?_⟩
        · change (a.1 * gLft) ^ (n + 1) = (a.1 * (gLft * an.1 * gLft⁻¹)) * gLft ^ (n + 1)
          rw [pow_succ', han, pow_succ']
          group
        · rw [hphi_mul, Pi.add_apply]
          have hc := hphi_conj gLft an (g⁻¹ * γ) 1 hgζ1
          simp only [hgLft, mul_inv_cancel_left, one_mul] at hc
          change phiObj a γ + phiObj cn γ = _
          rw [hc, hpan (g⁻¹ * γ), Finset.sum_range_succ', pow_zero, one_mul,
            add_comm _ (phiObj a γ)]
          exact congrArg (phiObj a γ + ·)
            (Finset.sum_congr rfl fun j _ => by rw [pow_succ, mul_assoc])
    rcases hpow_fac (p ^ e) with ⟨am, ham, hpam⟩
    have hk : (a.1 * gLft) ^ (p ^ e) ∈ res.ker := by
      rw [ham]
      exact res.ker.mul_mem am.2 hgp_ker
    refine ⟨hk, fun γ => ?_⟩
    have heq : (⟨(a.1 * gLft) ^ (p ^ e), hk⟩ : ↥res.ker) = am * ⟨gLft ^ (p ^ e), hgp_ker⟩ :=
      Subtype.ext ham
    rw [heq, hphi_mul, Pi.add_apply, hpam γ]
  -- Choose canonical right-coset representatives for `Subgroup.zpowers g` in `G`.
  let rcoset : G → Set G := fun γ => {δ : G | δ * γ⁻¹ ∈ Subgroup.zpowers g}
  have hrcoset_self : ∀ γ : G, γ ∈ rcoset γ := fun γ => by simp [rcoset]
  have hrcoset_eq : ∀ γ₁ γ₂ : G, γ₁ ∈ rcoset γ₂ → rcoset γ₁ = rcoset γ₂ := by
    intro γ₁ γ₂ h12
    ext δ
    change δ * γ₁⁻¹ ∈ Subgroup.zpowers g ↔ δ * γ₂⁻¹ ∈ Subgroup.zpowers g
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : δ * γ₂⁻¹ = (δ * γ₁⁻¹) * (γ₁ * γ₂⁻¹) := by group
      rw [this]
      exact Subgroup.mul_mem _ h h12
    · have : δ * γ₁⁻¹ = (δ * γ₂⁻¹) * (γ₁ * γ₂⁻¹)⁻¹ := by group
      rw [this]
      exact Subgroup.mul_mem _ h (Subgroup.inv_mem _ h12)
  let pickCoset : ∀ C : {C : Set G // C.Nonempty}, G :=
    fun C => (Nonempty.some (nonempty_subtype.mpr C.2)).1
  have hpick_mem : ∀ C : {C : Set G // C.Nonempty}, pickCoset C ∈ C.1 :=
    fun C => (Nonempty.some (nonempty_subtype.mpr C.2)).2
  let rep : G → G := fun γ => pickCoset ⟨rcoset γ, ⟨γ, hrcoset_self γ⟩⟩
  have hrep_mem : ∀ γ : G, rep γ ∈ rcoset γ := fun γ => hpick_mem ⟨rcoset γ, ⟨γ, hrcoset_self γ⟩⟩
  have hrep_idem : ∀ γ δ : G, δ ∈ rcoset γ → rep δ = rep γ := by
    intro γ δ hδ
    have heq : (⟨rcoset δ, ⟨δ, hrcoset_self δ⟩⟩ : {C : Set G // C.Nonempty}) =
        ⟨rcoset γ, ⟨γ, hrcoset_self γ⟩⟩ := Subtype.ext (hrcoset_eq δ γ hδ)
    exact congrArg pickCoset heq
  have hcoset_sum : ∀ (u : G → ZMod p) (γ : G),
      (∑ j ∈ Finset.range (p ^ e),
        if rep ((g⁻¹) ^ j * γ) = (g⁻¹) ^ j * γ then u ((g⁻¹) ^ j * γ) else 0) =
        u (rep γ) := by
    intro u γ
    -- Since `rep γ ∈ rcoset γ` and `orderOf g⁻¹ = p^e`, find the unique `j₀ < p^e` with
    -- `(g⁻¹) ^ j₀ * γ = rep γ`.
    rcases hrep_mem γ with ⟨m, hm⟩
    have hm' : rep γ * γ⁻¹ = (g⁻¹) ^ (-m) := by
      have h0 : g ^ m = rep γ * γ⁻¹ := hm
      rw [inv_zpow, zpow_neg, inv_inv, h0]
    have hord_inv : orderOf g⁻¹ = p ^ e := (orderOf_inv g).trans hord
    have hp_pos : (0 : ℤ) < ((p ^ e : ℕ) : ℤ) := Nat.cast_pos.mpr (pow_pos hp.pos e)
    let j₀ : ℕ := ((-m) % ((p ^ e : ℕ) : ℤ)).toNat
    have hj₀_lt : j₀ < p ^ e := by
      have hnn := Int.emod_nonneg (-m) hp_pos.ne'
      have hlt := Int.emod_lt_of_pos (-m) hp_pos
      have : (j₀ : ℤ) < (p ^ e : ℤ) := by rwa [Int.toNat_of_nonneg hnn]
      exact_mod_cast this
    have hj₀_eq : (g⁻¹) ^ j₀ * γ = rep γ := by
      have hnn := Int.emod_nonneg (-m) hp_pos.ne'
      have hjz : (j₀ : ℤ) = (-m) % ((p ^ e : ℕ) : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := (Int.mul_ediv_add_emod (-m) ((p ^ e : ℕ) : ℤ)).symm
      have hpow : (g⁻¹) ^ (-m) = (g⁻¹) ^ j₀ := by
        have hg1 : (g⁻¹) ^ (p ^ e) = 1 := hord_inv ▸ pow_orderOf_eq_one g⁻¹
        rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hg1, one_zpow, one_mul, ← hjz, zpow_natCast]
      rw [← hpow, ← hm', inv_mul_cancel_right]
    rw [Finset.sum_eq_single j₀]
    · rw [hj₀_eq, if_pos (hrep_idem γ (rep γ) (hrep_mem γ))]
    · intro j hj hne
      refine if_neg fun heq => hne ?_
      have hmem_j : (g⁻¹) ^ j * γ ∈ rcoset γ := by
        change ((g⁻¹) ^ j * γ) * γ⁻¹ ∈ Subgroup.zpowers g
        rw [mul_inv_cancel_right]
        exact ⟨-(j : ℤ), by simp⟩
      rw [hrep_idem γ _ hmem_j, ← hj₀_eq] at heq
      have hpeq : (g⁻¹) ^ j = (g⁻¹) ^ j₀ := mul_right_cancel heq.symm
      exact ((pow_injOn_Iio_orderOf (x := g⁻¹)).eq_iff
        (by rw [hord_inv]; exact Finset.mem_range.mp hj)
        (by rw [hord_inv]; exact hj₀_lt)).mp hpeq
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hj₀_lt))
  -- Step 5: Construct both `g_split` (order `p^e`) and `g_ram` (order `p^(e+1)`, collapsing `N`).
  let f_split : G → ZMod p := fun δ => if rep δ = δ then -w₀ δ else 0
  rcases hphi_surj f_split with ⟨a_split, ha_split⟩
  let g_split : E ≃ₐ[ℚ] E := a_split.1 * gLft
  have hres_split : res g_split = g := by
    rw [map_mul, MonoidHom.mem_ker.mp a_split.2, one_mul, hgLft]
  have hsplit_pow : g_split ^ (p ^ e) = 1 := by
    rcases htrace a_split with ⟨hk, htk⟩
    have h0 : phiObj ⟨g_split ^ (p ^ e), hk⟩ = 0 := by
      funext γ
      rw [htk γ, ha_split]
      change (∑ j ∈ Finset.range (p ^ e),
        if rep ((g⁻¹) ^ j * γ) = (g⁻¹) ^ j * γ then -w₀ ((g⁻¹) ^ j * γ) else 0) + w₀ γ = 0
      rw [hcoset_sum (fun δ => -w₀ δ) γ, hw₀_coset (rep γ) γ (hrep_mem γ), neg_add_cancel]
    exact congrArg Subtype.val (hphi_inj (h0.trans hphi_one.symm))
  have hord_split : orderOf g_split = p ^ e :=
    Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hsplit_pow)
      (by rw [← hord, ← hres_split]; exact orderOf_map_dvd res g_split)
  let indG : G → ZMod p := fun δ => if δ ∈ Subgroup.zpowers g then 1 else 0
  let f_ram : G → ZMod p := fun δ => if rep δ = δ then indG δ - w₀ δ else 0
  rcases hphi_surj f_ram with ⟨a_ram, ha_ram⟩
  let g_ram : E ≃ₐ[ℚ] E := a_ram.1 * gLft
  have hres_ram : res g_ram = g := by
    rw [map_mul, MonoidHom.mem_ker.mp a_ram.2, one_mul, hgLft]
  rcases htrace a_ram with ⟨hk_ram, htk_ram⟩
  have hram_phi : phiObj ⟨g_ram ^ (p ^ e), hk_ram⟩ = indG := by
    funext γ
    rw [htk_ram γ, ha_ram]
    simp only [f_ram]
    rw [hcoset_sum (fun δ => indG δ - w₀ δ) γ, hw₀_coset (rep γ) γ (hrep_mem γ), sub_add_cancel]
    have hiff : rep γ ∈ Subgroup.zpowers g ↔ γ ∈ Subgroup.zpowers g := by
      have hm : rep γ * γ⁻¹ ∈ Subgroup.zpowers g := hrep_mem γ
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have : γ = (rep γ * γ⁻¹)⁻¹ * rep γ := by group
        rw [this]
        exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hm) h
      · have : rep γ = (rep γ * γ⁻¹) * γ := by group
        rw [this]
        exact Subgroup.mul_mem _ hm h
    by_cases hγ : γ ∈ Subgroup.zpowers g <;> simp [indG, hγ, hiff]
  have hram_ne1 : g_ram ^ (p ^ e) ≠ 1 := fun h1 => by
    have heq : (⟨g_ram ^ (p ^ e), hk_ram⟩ : ↥res.ker) = 1 := Subtype.ext h1
    have hv := congrFun hram_phi 1
    rw [heq, hphi_one, Pi.zero_apply] at hv
    simp [indG] at hv
  have hram_pow_succ : g_ram ^ (p ^ (e + 1)) = 1 := by
    rw [pow_succ, pow_mul]
    have hkerp : (⟨g_ram ^ (p ^ e), hk_ram⟩ : ↥res.ker) ^ p = 1 := by
      apply hphi_inj
      rw [hphi_one]
      funext γ
      have hz := hphi_zpow ⟨g_ram ^ (p ^ e), hk_ram⟩ (p : ℤ) γ
      rw [zpow_natCast, Int.cast_natCast, CharP.cast_eq_zero (ZMod p) p, zero_mul] at hz
      exact hz
    exact congrArg Subtype.val hkerp
  have hord_ram : orderOf g_ram = p ^ (e + 1) := by
    rcases (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hram_pow_succ) with ⟨t, htle, ht⟩
    have hnot : ¬ t ≤ e := fun hle => hram_ne1 (by
      rw [← Nat.sub_add_cancel hle, add_comm, pow_add, pow_mul, ← ht, pow_orderOf_eq_one, one_pow])
    have hteq : t = e + 1 := by omega
    rw [ht, hteq]
  -- Normalizer-collapse verification!
  have hnorm_collapse : ∀ hLft : E ≃ₐ[ℚ] E,
      hLft ∈ Subgroup.normalizer (Subgroup.zpowers g_ram : Set (E ≃ₐ[ℚ] E)) →
      res hLft ∈ Subgroup.zpowers g := by
    intro hLft hhLft
    have hmem : hLft * g_ram * hLft⁻¹ ∈ Subgroup.zpowers g_ram :=
      (Subgroup.mem_normalizer_iff.mp hhLft g_ram).mp ⟨1, zpow_one g_ram⟩
    rcases hmem with ⟨c, hc⟩
    have hpow_conj : hLft * g_ram ^ (p ^ e) * hLft⁻¹ = (g_ram ^ (p ^ e)) ^ c := by
      have h1 : (hLft * g_ram * hLft⁻¹) ^ (p ^ e) = hLft * g_ram ^ (p ^ e) * hLft⁻¹ :=
        conj_pow (i := p ^ e)
      rw [← h1, ← hc, ← zpow_natCast, ← zpow_mul, mul_comm c, zpow_mul, zpow_natCast]
    rcases hchi_ex (res hLft) with ⟨χh, hχh0, hχh⟩
    have hlhs := hphi_conj hLft ⟨g_ram ^ (p ^ e), hk_ram⟩ 1 χh hχh
    rw [mul_one, hram_phi] at hlhs
    have hind1 : indG 1 = 1 := if_pos (Subgroup.one_mem _)
    rw [hind1, mul_one] at hlhs
    have hker_eq : (⟨hLft * g_ram ^ (p ^ e) * hLft⁻¹,
        res.normal_ker.conj_mem _ hk_ram hLft⟩ : ↥res.ker) =
        ⟨g_ram ^ (p ^ e), hk_ram⟩ ^ c := Subtype.ext hpow_conj
    rw [hker_eq, hphi_zpow, hram_phi] at hlhs
    by_contra hnot
    have hind0 : indG (res hLft) = 0 := if_neg hnot
    rw [hind0, mul_zero] at hlhs
    exact hχh0 hlhs.symm
  refine ⟨E, hFD_E, hE_gal, g_ram, g_split, hFE, hfr_E,
    fun x => (hres_val g_ram x).trans (by rw [hres_ram]),
    fun x => (hres_val g_split x).trans (by rw [hres_split]),
    hord_ram, hord_split, fun hLft hhLft => ?_⟩
  rcases hnorm_collapse hLft hhLft with ⟨m, hm⟩
  exact ⟨m, fun x => (hres_val hLft x).trans (by rw [← hm])⟩

/-! ### Part IV: Continuum family of self-normalizing rigid `ℤ_[p]`-fields and main disproof -/

/-- Countability of `AlgebraicClosure ℚ`, together with a surjective enumeration
`ℕ → AlgebraicClosure ℚ`. -/
private lemma exists_surjective_nat_algClosureRat :
    ∃ f : ℕ → AlgebraicClosure ℚ, Function.Surjective f := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := isAlgebraic_algClosureRat
  have : Countable (Polynomial ℚ) := by
    let mkPoly : (Σ d : ℕ, Fin (d + 1) → ℚ) → Polynomial ℚ := fun ⟨d, c⟩ =>
      ∑ i : Fin (d + 1), Polynomial.C (c i) * Polynomial.X ^ i.1
    refine Function.Surjective.countable (f := mkPoly) fun P => ?_
    refine ⟨⟨P.natDegree, fun i => P.coeff i.1⟩, Polynomial.ext fun n => ?_⟩
    simp only [mkPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    by_cases hn : n ≤ P.natDegree
    · rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_of_le hn⟩]
      · simp
      · intro i _ hne
        have hin : n ≠ i.1 := fun h => hne (Fin.ext h.symm)
        simp [hin]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hin : n ≠ i.1 := by omega
      simp [hin]
  have : Countable {P : Polynomial ℚ // P ≠ 0} := Subtype.countable
  have hcnt : Countable (AlgebraicClosure ℚ) := by
    have huniv : (Set.univ : Set (AlgebraicClosure ℚ)) =
        ⋃ P : {P : Polynomial ℚ // P ≠ 0},
          {x : AlgebraicClosure ℚ | (P.1.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsRoot x} := by
      ext x
      refine ⟨fun _ => Set.mem_iUnion.mpr ?_, fun _ => Set.mem_univ x⟩
      have hx : IsIntegral ℚ x := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral
      refine ⟨⟨minpoly ℚ x, minpoly.ne_zero hx⟩, ?_⟩
      change ((minpoly ℚ x).map (algebraMap ℚ (AlgebraicClosure ℚ))).IsRoot x
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact minpoly.aeval ℚ x
    have hcu : (Set.univ : Set (AlgebraicClosure ℚ)).Countable := by
      rw [huniv]
      refine Set.countable_iUnion fun P => ?_
      have hP0 : P.1.map (algebraMap ℚ (AlgebraicClosure ℚ)) ≠ 0 := Polynomial.map_ne_zero P.2
      exact (Polynomial.finite_setOfPred_isRoot hP0).countable
    exact Set.countable_univ_iff.mp hcu
  have : Countable (AlgebraicClosure ℚ) := hcnt
  exact exists_surjective_nat (AlgebraicClosure ℚ)

/-- Fixed surjective enumeration of `AlgebraicClosure ℚ`. -/
private noncomputable def enumAlgRat : ℕ → AlgebraicClosure ℚ :=
  (Nonempty.some (nonempty_subtype.mpr exists_surjective_nat_algClosureRat)).1

private lemma enumAlgRat_surjective : Function.Surjective enumAlgRat :=
  (Nonempty.some (nonempty_subtype.mpr exists_surjective_nat_algClosureRat)).2

/-- Existence of a primitive `p`-th root of unity in `AlgebraicClosure ℚ` for every prime `p`. -/
private lemma exists_primRoot_algClosureRat (p : ℕ) (hp : p.Prime) :
    ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ p := by
  have hdeg : (Polynomial.cyclotomic p (AlgebraicClosure ℚ)).degree ≠ 0 :=
    (Polynomial.degree_cyclotomic_pos p (AlgebraicClosure ℚ) hp.pos).ne'
  rcases IsAlgClosed.exists_root _ hdeg with ⟨ζ, hζ⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p : AlgebraicClosure ℚ) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff (n := p)).mp hζ⟩

/-- Chosen primitive `p`-th root of unity in `AlgebraicClosure ℚ`. -/
private noncomputable def chosenPrimRoot (p : ℕ) (hp : p.Prime) : AlgebraicClosure ℚ :=
  (Nonempty.some (nonempty_subtype.mpr (exists_primRoot_algClosureRat p hp))).1

private lemma chosenPrimRoot_spec (p : ℕ) (hp : p.Prime) :
    IsPrimitiveRoot (chosenPrimRoot p hp) p :=
  (Nonempty.some (nonempty_subtype.mpr (exists_primRoot_algClosureRat p hp))).2

/-- Every element of `AlgebraicClosure ℚ` lies in a finite Galois extension of `ℚ`. -/
private lemma exists_finite_galois_containing (x : AlgebraicClosure ℚ) :
    ∃ F : IntermediateField ℚ (AlgebraicClosure ℚ),
      FiniteDimensional ℚ F ∧ IsGalois ℚ F ∧ x ∈ F := by
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := isAlgClosure_algClosureRat
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := isAlgebraic_algClosureRat
  have : Normal ℚ (AlgebraicClosure ℚ) := IsAlgClosure.normal ℚ (AlgebraicClosure ℚ)
  let K : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.adjoin ℚ ({x} : Set (AlgebraicClosure ℚ))
  have : FiniteDimensional ℚ K :=
    IntermediateField.adjoin.finiteDimensional
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral)
  let F : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.normalClosure ℚ ↥K (AlgebraicClosure ℚ)
  have hFD : FiniteDimensional ℚ F := normalClosure.is_finiteDimensional ℚ ↥K (AlgebraicClosure ℚ)
  have hGal : IsGalois ℚ F :=
    { to_isSeparable := inferInstance
      to_normal := normalClosure.normal ℚ ↥K (AlgebraicClosure ℚ) }
  have hxF : x ∈ F := by
    let inc : ↥K →ₐ[ℚ] AlgebraicClosure ℚ := K.val
    exact inc.fieldRange_le_normalClosure
      ⟨⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩, rfl⟩
  exact ⟨F, hFD, hGal, hxF⟩

/-- The compositum `F₁ ⊔ F₂` of two finite Galois extensions of `ℚ` in `AlgebraicClosure ℚ` is a
finite Galois extension of `ℚ`. -/
private lemma finite_galois_sup (F₁ F₂ : IntermediateField ℚ (AlgebraicClosure ℚ))
    [FiniteDimensional ℚ F₁] [FiniteDimensional ℚ F₂]
    [hGal₁ : IsGalois ℚ F₁] [hGal₂ : IsGalois ℚ F₂] :
    FiniteDimensional ℚ ↥(F₁ ⊔ F₂) ∧ IsGalois ℚ ↥(F₁ ⊔ F₂) := by
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := isAlgClosure_algClosureRat
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := isAlgebraic_algClosureRat
  have : IsGalois ℚ (AlgebraicClosure ℚ) := isGalois_of_perfect_closure ℚ (AlgebraicClosure ℚ)
  have hFD : FiniteDimensional ℚ ↥(F₁ ⊔ F₂) := inferInstance
  have : Normal ℚ F₁ := hGal₁.to_normal
  have : Normal ℚ F₂ := hGal₂.to_normal
  have hfix : (F₁ ⊔ F₂).fixingSubgroup = F₁.fixingSubgroup ⊓ F₂.fixingSubgroup := by
    ext σ
    simp only [Subgroup.mem_inf, IntermediateField.mem_fixingSubgroup_iff]
    refine ⟨fun h => ⟨fun x hx => h x ((le_sup_left : F₁ ≤ F₁ ⊔ F₂) hx),
      fun x hx => h x ((le_sup_right : F₂ ≤ F₁ ⊔ F₂) hx)⟩, fun ⟨h₁, h₂⟩ => ?_⟩
    let Efix : IntermediateField ℚ (AlgebraicClosure ℚ) :=
      { carrier := {x | σ x = x}
        algebraMap_mem' := σ.commutes
        zero_mem' := map_zero σ
        one_mem' := map_one σ
        add_mem' := fun {_ _} ha hb => by change σ (_ + _) = _; rw [map_add, ha, hb]
        mul_mem' := fun {_ _} ha hb => by change σ (_ * _) = _; rw [map_mul, ha, hb]
        inv_mem' := fun {_} ha => by change σ (_⁻¹) = _; rw [map_inv₀, ha] }
    have hle : F₁ ⊔ F₂ ≤ Efix := sup_le (fun x hx => h₁ x hx) (fun x hx => h₂ x hx)
    exact fun x hx => hle hx
  have hN₁ : F₁.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois F₁).mpr hGal₁
  have hN₂ : F₂.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois F₂).mpr hGal₂
  have hN : (F₁ ⊔ F₂).fixingSubgroup.Normal := by
    rw [hfix]
    exact Subgroup.normal_inf_normal F₁.fixingSubgroup F₂.fixingSubgroup
  exact ⟨hFD, (InfiniteGalois.normal_iff_isGalois (F₁ ⊔ F₂)).mp hN⟩

/-- Data packaged at each stage of the branched rigid `ℤ_[p]`-tower in `AlgebraicClosure ℚ`. -/
private structure RigidStage (p : ℕ) (hp : p.Prime) : Type where
  F : IntermediateField ℚ (AlgebraicClosure ℚ)
  fin : FiniteDimensional ℚ F
  gal : IsGalois ℚ F
  zeta_mem : chosenPrimRoot p hp ∈ F
  e : ℕ
  g : F ≃ₐ[ℚ] F
  ord : orderOf g = p ^ e
  fix_zeta : g ⟨chosenPrimRoot p hp, zeta_mem⟩ = ⟨chosenPrimRoot p hp, zeta_mem⟩

/-- Base stage `k = 0` of the rigid `ℤ_[p]`-tower: normal closure of `ℚ(ζ_p)` with `g₀ = 1` and
`e₀ = 0`. -/
private noncomputable def rigidStageZero (p : ℕ) (hp : p.Prime) : RigidStage p hp :=
  let c := Nonempty.some
    (nonempty_subtype.mpr (exists_finite_galois_containing (chosenPrimRoot p hp)))
  { F := c.1
    fin := c.2.1
    gal := c.2.2.1
    zeta_mem := c.2.2.2
    e := 0
    g := 1
    ord := by simp
    fix_zeta := rfl }

/-- Bit-independent pre-branching extension above `S : RigidStage p hp` at step `k`: absorbs
`enumAlgRat k`, lifts `S.g` to a `p`-primary automorphism of order `p ^ eMid`, and performs one
twisted regular Kummer wreath-product extension yielding both `g_ram` (order `p ^ (eMid + 1)`,
collapsing normalizers) and `g_split` (order `p ^ eMid`). -/
private structure RigidPreStep {p : ℕ} {hp : p.Prime} (k : ℕ) (S : RigidStage p hp) : Type where
  E : IntermediateField ℚ (AlgebraicClosure ℚ)
  fin : FiniteDimensional ℚ E
  gal : IsGalois ℚ E
  le : S.F ≤ E
  enum_mem : enumAlgRat k ∈ E
  eMid : ℕ
  le_e : S.e ≤ eMid
  gRam : E ≃ₐ[ℚ] E
  gSplit : E ≃ₐ[ℚ] E
  ram_res : ∀ x : S.F, (gRam ⟨x.1, le x.2⟩).1 = (S.g x).1
  split_res : ∀ x : S.F, (gSplit ⟨x.1, le x.2⟩).1 = (S.g x).1
  ram_ord : orderOf gRam = p ^ (eMid + 1)
  split_ord : orderOf gSplit = p ^ eMid
  ram_norm : ∀ hLft : E ≃ₐ[ℚ] E,
    hLft ∈ Subgroup.normalizer (Subgroup.zpowers gRam : Set (E ≃ₐ[ℚ] E)) →
    ∃ m : ℤ, ∀ x : S.F, (hLft ⟨x.1, le x.2⟩).1 = ((S.g ^ m) x).1

private lemma nonempty_rigidPreStep {p : ℕ} {hp : p.Prime} (k : ℕ) (S : RigidStage p hp) :
    Nonempty (RigidPreStep k S) := by
  have : FiniteDimensional ℚ S.F := S.fin
  have : IsGalois ℚ S.F := S.gal
  rcases exists_finite_galois_containing (enumAlgRat k) with ⟨Mk, hMk_fin, hMk_gal, hxk⟩
  have : FiniteDimensional ℚ Mk := hMk_fin
  have : IsGalois ℚ Mk := hMk_gal
  rcases finite_galois_sup S.F Mk with ⟨hsup_fin, hsup_gal⟩
  set F' : IntermediateField ℚ (AlgebraicClosure ℚ) := S.F ⊔ Mk
  have : FiniteDimensional ℚ F' := hsup_fin
  have : IsGalois ℚ F' := hsup_gal
  have hSF' : S.F ≤ F' := le_sup_left
  have hxk' : enumAlgRat k ∈ F' := (le_sup_right : Mk ≤ F') hxk
  rcases galois_pPrimary_lift p hp S.F F' hSF' S.g S.e S.ord with
    ⟨eMid, g', hle_e, hg'_res, hg'_ord⟩
  have hζF' : chosenPrimRoot p hp ∈ F' := hSF' S.zeta_mem
  have hg'_ζ : g' ⟨chosenPrimRoot p hp, hζF'⟩ = ⟨chosenPrimRoot p hp, hζF'⟩ := by
    apply Subtype.ext
    have h1 := hg'_res ⟨chosenPrimRoot p hp, S.zeta_mem⟩
    rw [S.fix_zeta] at h1
    exact h1
  rcases kummer_wreath_normalizer_collapse p hp F' hζF'
    (chosenPrimRoot_spec p hp).pow_eq_one ((chosenPrimRoot_spec p hp).ne_one hp.one_lt)
    g' eMid hg'_ord hg'_ζ with
    ⟨E, hE_fin, hE_gal, gRam, gSplit, hF'E, _, hram_r, hsplit_r, hram_o, hsplit_o, hram_n⟩
  have hSE : S.F ≤ E := le_trans hSF' hF'E
  have hg'_pow_res : ∀ (m : ℤ) (x : S.F), ((g' ^ m) ⟨x.1, hSF' x.2⟩).1 = ((S.g ^ m) x).1 := by
    intro m
    induction m using Int.induction_on with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [add_comm (n : ℤ) 1, zpow_one_add, zpow_one_add,
        AlgEquiv.mul_apply, AlgEquiv.mul_apply]
      have h1 : (g' ^ (n : ℤ)) ⟨x.1, hSF' x.2⟩ =
          ⟨((S.g ^ (n : ℤ)) x).1, hSF' ((S.g ^ (n : ℤ)) x).2⟩ :=
        Subtype.ext (ih x)
      rw [h1, hg'_res]
    | pred n ih =>
      intro x
      have hg'_inv : ∀ y : S.F, (g'⁻¹ ⟨y.1, hSF' y.2⟩).1 = (S.g⁻¹ y).1 := fun y => by
        have h1 := hg'_res (S.g⁻¹ y)
        have h2 : (S.g (S.g⁻¹ y)).1 = y.1 := congrArg Subtype.val (S.g.apply_symm_apply y)
        rw [h2] at h1
        have h3 : g' ⟨(S.g⁻¹ y).1, hSF' (S.g⁻¹ y).2⟩ = ⟨y.1, hSF' y.2⟩ := Subtype.ext h1
        have h4 := congrArg (fun u : F' => (g'.symm u).1) h3
        simpa using h4.symm
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by omega, zpow_add, zpow_add,
        zpow_neg_one, zpow_neg_one, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
      have h1 : (g' ^ (-(n : ℤ))) ⟨x.1, hSF' x.2⟩ =
          ⟨((S.g ^ (-(n : ℤ))) x).1, hSF' ((S.g ^ (-(n : ℤ))) x).2⟩ := Subtype.ext (ih x)
      rw [h1, hg'_inv]
  exact ⟨{
    E := E
    fin := hE_fin
    gal := hE_gal
    le := hSE
    enum_mem := hF'E hxk'
    eMid := eMid
    le_e := hle_e
    gRam := gRam
    gSplit := gSplit
    ram_res := fun x => (hram_r ⟨x.1, hSF' x.2⟩).trans (hg'_res x)
    split_res := fun x => (hsplit_r ⟨x.1, hSF' x.2⟩).trans (hg'_res x)
    ram_ord := hram_o
    split_ord := hsplit_o
    ram_norm := fun hLft hh => by
      rcases hram_n hLft hh with ⟨m, hm⟩
      exact ⟨m, fun x => (hm ⟨x.1, hSF' x.2⟩).trans (hg'_pow_res m x)⟩ }⟩

private noncomputable def rigidPreStep {p : ℕ} {hp : p.Prime} (k : ℕ) (S : RigidStage p hp) :
    RigidPreStep k S :=
  Nonempty.some (nonempty_rigidPreStep k S)

/-- Second Kummer wreath-product step on top of `(rigidPreStep k S).gSplit`, used when the branch
bit `b = true`: keeps the restriction to `pre.E` equal to `pre.gSplit` (order `p ^ pre.eMid`) while
raising the order to `p ^ (pre.eMid + 1)` and collapsing normalizers into `⟨pre.gSplit⟩`. -/
private structure RigidTrueStep {p : ℕ} {hp : p.Prime} {k : ℕ} {S : RigidStage p hp}
    (pre : RigidPreStep k S) : Type where
  E2 : IntermediateField ℚ (AlgebraicClosure ℚ)
  fin : FiniteDimensional ℚ E2
  gal : IsGalois ℚ E2
  le : pre.E ≤ E2
  g2 : E2 ≃ₐ[ℚ] E2
  res : ∀ x : pre.E, (g2 ⟨x.1, le x.2⟩).1 = (pre.gSplit x).1
  ord : orderOf g2 = p ^ (pre.eMid + 1)
  norm : ∀ hLft : E2 ≃ₐ[ℚ] E2,
    hLft ∈ Subgroup.normalizer (Subgroup.zpowers g2 : Set (E2 ≃ₐ[ℚ] E2)) →
    ∃ m : ℤ, ∀ x : pre.E, (hLft ⟨x.1, le x.2⟩).1 = ((pre.gSplit ^ m) x).1

private lemma nonempty_rigidTrueStep {p : ℕ} {hp : p.Prime} {k : ℕ} {S : RigidStage p hp}
    (pre : RigidPreStep k S) : Nonempty (RigidTrueStep pre) := by
  have : FiniteDimensional ℚ pre.E := pre.fin
  have : IsGalois ℚ pre.E := pre.gal
  have hζE : chosenPrimRoot p hp ∈ pre.E := pre.le S.zeta_mem
  have hfix : pre.gSplit ⟨chosenPrimRoot p hp, hζE⟩ = ⟨chosenPrimRoot p hp, hζE⟩ :=
    Subtype.ext ((pre.split_res ⟨chosenPrimRoot p hp, S.zeta_mem⟩).trans
      (congrArg Subtype.val S.fix_zeta))
  rcases kummer_wreath_normalizer_collapse p hp pre.E hζE
    (chosenPrimRoot_spec p hp).pow_eq_one ((chosenPrimRoot_spec p hp).ne_one hp.one_lt)
    pre.gSplit pre.eMid pre.split_ord hfix with
    ⟨E2, hfin, hgal, g2, _, hle, _, hres, _, hord, _, hnorm⟩
  exact ⟨⟨E2, hfin, hgal, hle, g2, hres, hord, hnorm⟩⟩

/-- Advance `S : RigidStage p hp` at step `k` according to branch bit `b : Bool`. -/
private noncomputable def rigidStageNext {p : ℕ} {hp : p.Prime} (k : ℕ) (S : RigidStage p hp)
    (b : Bool) : RigidStage p hp :=
  let pre := rigidPreStep k S
  match b with
  | false =>
    { F := pre.E
      fin := pre.fin
      gal := pre.gal
      zeta_mem := pre.le S.zeta_mem
      e := pre.eMid + 1
      g := pre.gRam
      ord := pre.ram_ord
      fix_zeta := Subtype.ext
        ((pre.ram_res ⟨chosenPrimRoot p hp, S.zeta_mem⟩).trans
          (congrArg Subtype.val S.fix_zeta)) }
  | true =>
    let tr := Nonempty.some (nonempty_rigidTrueStep pre)
    { F := tr.E2
      fin := tr.fin
      gal := tr.gal
      zeta_mem := tr.le (pre.le S.zeta_mem)
      e := pre.eMid + 1
      g := tr.g2
      ord := tr.ord
      fix_zeta := Subtype.ext
        ((tr.res ⟨chosenPrimRoot p hp, pre.le S.zeta_mem⟩).trans
          ((pre.split_res ⟨chosenPrimRoot p hp, S.zeta_mem⟩).trans
            (congrArg Subtype.val S.fix_zeta))) }

/-- Full branched rigid tower `k ↦ rigidTower p hp ε k`. -/
private noncomputable def rigidTower (p : ℕ) (hp : p.Prime) (ε : ℕ → Bool) :
    ℕ → RigidStage p hp
  | 0 => rigidStageZero p hp
  | k + 1 => rigidStageNext k (rigidTower p hp ε k) (ε k)

/-- Stepwise invariants of `rigidTower p hp ε`: inclusion, exhaustion of `enumAlgRat`, strict growth
of exponents, restriction compatibility, normalizer collapse, and branching invariant on `pre.E`. -/
private lemma rigidTower_step_props (p : ℕ) (hp : p.Prime) (ε : ℕ → Bool) (k : ℕ) :
    let S := rigidTower p hp ε k
    let T := rigidTower p hp ε (k + 1)
    let pre := rigidPreStep k S
    ∃ (hST : S.F ≤ T.F) (hpreT : pre.E ≤ T.F),
      enumAlgRat k ∈ T.F ∧
      S.e + 1 ≤ T.e ∧
      (∀ x : S.F, (T.g ⟨x.1, hST x.2⟩).1 = (S.g x).1) ∧
      (∀ hLft : T.F ≃ₐ[ℚ] T.F,
        hLft ∈ Subgroup.normalizer (Subgroup.zpowers T.g : Set (T.F ≃ₐ[ℚ] T.F)) →
        ∃ m : ℤ, ∀ x : S.F, (hLft ⟨x.1, hST x.2⟩).1 = ((S.g ^ m) x).1) ∧
      (∀ x : pre.E, (T.g ⟨x.1, hpreT x.2⟩).1 =
        ((if ε k = false then pre.gRam else pre.gSplit) x).1) := by
  dsimp only [rigidTower, rigidStageNext]
  set S := rigidTower p hp ε k
  set pre := rigidPreStep k S
  cases hb : ε k with
  | false =>
    dsimp only
    exact ⟨pre.le, le_rfl, pre.enum_mem, Nat.succ_le_succ pre.le_e, pre.ram_res, pre.ram_norm,
      fun _ => rfl⟩
  | true =>
    dsimp only
    set tr := Nonempty.some (nonempty_rigidTrueStep pre)
    have hpow_res : ∀ (m : ℤ) (x : S.F),
        ((pre.gSplit ^ m) ⟨x.1, pre.le x.2⟩).1 = ((S.g ^ m) x).1 := by
      intro m
      induction m using Int.induction_on with
      | zero => intro _; rfl
      | succ n ih =>
        intro x
        rw [add_comm (n : ℤ) 1, zpow_one_add, zpow_one_add,
          AlgEquiv.mul_apply, AlgEquiv.mul_apply]
        have h1 : (pre.gSplit ^ (n : ℤ)) ⟨x.1, pre.le x.2⟩ =
            ⟨((S.g ^ (n : ℤ)) x).1, pre.le ((S.g ^ (n : ℤ)) x).2⟩ := Subtype.ext (ih x)
        rw [h1, pre.split_res]
      | pred n ih =>
        intro x
        have hinv : ∀ y : S.F, (pre.gSplit⁻¹ ⟨y.1, pre.le y.2⟩).1 = (S.g⁻¹ y).1 := fun y => by
          have h1 := pre.split_res (S.g⁻¹ y)
          rw [show (S.g (S.g⁻¹ y)).1 = y.1 from
            congrArg Subtype.val (S.g.apply_symm_apply y)] at h1
          have h2 : pre.gSplit ⟨(S.g⁻¹ y).1, pre.le (S.g⁻¹ y).2⟩ = ⟨y.1, pre.le y.2⟩ :=
            Subtype.ext h1
          simpa using (congrArg (fun u : pre.E => (pre.gSplit.symm u).1) h2).symm
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by omega, zpow_add, zpow_add,
          zpow_neg_one, zpow_neg_one, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
        have h1 : (pre.gSplit ^ (-(n : ℤ))) ⟨x.1, pre.le x.2⟩ =
            ⟨((S.g ^ (-(n : ℤ))) x).1, pre.le ((S.g ^ (-(n : ℤ))) x).2⟩ := Subtype.ext (ih x)
        rw [h1, hinv]
    refine ⟨le_trans pre.le tr.le, tr.le, tr.le pre.enum_mem, Nat.succ_le_succ pre.le_e,
      fun x => (tr.res ⟨x.1, pre.le x.2⟩).trans (pre.split_res x),
      fun hLft hh => ?_,
      fun x => by simpa using tr.res x⟩
    rcases tr.norm hLft hh with ⟨m, hm⟩
    exact ⟨m, fun x => (hm ⟨x.1, pre.le x.2⟩).trans (hpow_res m x)⟩

/-- Multi-step monotonicity and compatibility of `rigidTower p hp ε` for `j ≤ k`. -/
private lemma rigidTower_mono (p : ℕ) (hp : p.Prime) (ε : ℕ → Bool) :
    (∀ k : ℕ, k ≤ (rigidTower p hp ε k).e) ∧
    (∀ {j k : ℕ}, j ≤ k →
      ∃ hle : (rigidTower p hp ε j).F ≤ (rigidTower p hp ε k).F,
        (rigidTower p hp ε j).e ≤ (rigidTower p hp ε k).e ∧
        ∀ (n : ℕ) (x : (rigidTower p hp ε j).F),
          (((rigidTower p hp ε k).g ^ n) ⟨x.1, hle x.2⟩).1 =
            (((rigidTower p hp ε j).g ^ n) x).1) := by
  have hexp : ∀ k : ℕ, k ≤ (rigidTower p hp ε k).e := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rcases rigidTower_step_props p hp ε k with ⟨_, _, _, hle_e, _, _, _⟩
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hle_e)
  refine ⟨hexp, fun {j k} hjk => ?_⟩
  induction hjk with
  | refl => exact ⟨le_rfl, le_rfl, fun _ _ => rfl⟩
  | @step m hjm ih =>
    rcases ih with ⟨hjm_F, hjm_e, hjm_g⟩
    rcases rigidTower_step_props p hp ε m with ⟨hm_F, _, _, hm_e, hm_g, _, _⟩
    have hm_pow : ∀ (n : ℕ) (y : (rigidTower p hp ε m).F),
        (((rigidTower p hp ε (m + 1)).g ^ n) ⟨y.1, hm_F y.2⟩).1 =
          (((rigidTower p hp ε m).g ^ n) y).1 := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ihn =>
        intro y
        rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply]
        have h1 : ((rigidTower p hp ε (m + 1)).g ^ n) ⟨y.1, hm_F y.2⟩ =
            ⟨(((rigidTower p hp ε m).g ^ n) y).1,
              hm_F (((rigidTower p hp ε m).g ^ n) y).2⟩ := Subtype.ext (ihn y)
        rw [h1, hm_g]
    exact ⟨le_trans hjm_F hm_F, le_trans hjm_e (le_of_lt hm_e),
      fun n x => (hm_pow n ⟨x.1, hjm_F x.2⟩).trans (hjm_g n x)⟩

/-- Restriction homomorphism `(AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (F ≃ₐ[ℚ] F)` for any
Galois intermediate field `F`. -/
private noncomputable def resToGalField (F : IntermediateField ℚ (AlgebraicClosure ℚ))
    [IsGalois ℚ F] :
    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (F ≃ₐ[ℚ] F) :=
  have : Normal ℚ F := IsGalois.to_normal
  AlgEquiv.restrictNormalHom F

private lemma resToGalField_val (F : IntermediateField ℚ (AlgebraicClosure ℚ)) [IsGalois ℚ F]
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (x : F) :
    (resToGalField F σ x).1 = σ x.1 :=
  have : Normal ℚ F := IsGalois.to_normal
  AlgEquiv.restrictNormal_commutes σ F x

/-- Stage-`k` `p`-adic action `z ↦ g_k ^ (toZModPow e_k z).val` and its coherence across `j ≤ k`. -/
private noncomputable def rigidStageAct (p : ℕ) [hp : Fact p.Prime] (ε : ℕ → Bool)
    (z : PadicInt p) (k : ℕ) :
    (rigidTower p hp.out ε k).F ≃ₐ[ℚ] (rigidTower p hp.out ε k).F :=
  (rigidTower p hp.out ε k).g ^ (PadicInt.toZModPow (rigidTower p hp.out ε k).e z).val

private lemma rigidStageAct_compat (p : ℕ) [hp : Fact p.Prime] (ε : ℕ → Bool) (z : PadicInt p)
    {j k : ℕ} (hjk : j ≤ k) {x : AlgebraicClosure ℚ}
    (hxj : x ∈ (rigidTower p hp.out ε j).F) (hxk : x ∈ (rigidTower p hp.out ε k).F) :
    (rigidStageAct p ε z k ⟨x, hxk⟩).1 = (rigidStageAct p ε z j ⟨x, hxj⟩).1 := by
  rcases (rigidTower_mono p hp.out ε).2 hjk with ⟨_, hle_e, hpow⟩
  simp only [rigidStageAct]
  rw [hpow _ ⟨x, hxj⟩]
  set Sj := rigidTower p hp.out ε j
  set Sk := rigidTower p hp.out ε k
  have hmod : (PadicInt.toZModPow Sk.e z).val ≡ (PadicInt.toZModPow Sj.e z).val [MOD p ^ Sj.e] := by
    have hcast : ZMod.cast (PadicInt.toZModPow Sk.e z) = PadicInt.toZModPow Sj.e z :=
      PadicInt.cast_toZModPow Sj.e Sk.e hle_e z
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_val, hcast, ZMod.natCast_zmod_val]
  have hpow_eq : Sj.g ^ (PadicInt.toZModPow Sk.e z).val =
      Sj.g ^ (PadicInt.toZModPow Sj.e z).val := by
    have hpow1 : Sj.g ^ (p ^ Sj.e) = 1 := Sj.ord ▸ pow_orderOf_eq_one Sj.g
    rw [← Nat.div_add_mod (PadicInt.toZModPow Sk.e z).val (p ^ Sj.e),
      ← Nat.div_add_mod (PadicInt.toZModPow Sj.e z).val (p ^ Sj.e)]
    have hm : (PadicInt.toZModPow Sk.e z).val % p ^ Sj.e =
        (PadicInt.toZModPow Sj.e z).val % p ^ Sj.e := hmod
    rw [pow_add, pow_mul, hpow1, one_pow, one_mul,
      pow_add, pow_mul, hpow1, one_pow, one_mul, hm]
  rw [hpow_eq]

private lemma rigidStageAct_add (p : ℕ) [hp : Fact p.Prime] (ε : ℕ → Bool)
    (z₁ z₂ : PadicInt p) (k : ℕ) :
    rigidStageAct p ε (z₁ + z₂) k = rigidStageAct p ε z₁ k * rigidStageAct p ε z₂ k := by
  set S := rigidTower p hp.out ε k
  have hpow1 : S.g ^ (p ^ S.e) = 1 := S.ord ▸ pow_orderOf_eq_one S.g
  simp only [rigidStageAct, map_add, ← pow_add]
  have hval : (PadicInt.toZModPow S.e z₁ + PadicInt.toZModPow S.e z₂).val =
      ((PadicInt.toZModPow S.e z₁).val + (PadicInt.toZModPow S.e z₂).val) % p ^ S.e :=
    ZMod.val_add _ _
  have hdiv := (Nat.div_add_mod
    ((PadicInt.toZModPow S.e z₁).val + (PadicInt.toZModPow S.e z₂).val) (p ^ S.e)).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, hpow1, one_pow, one_mul]
  rw [hval]

/-- Every element of `AlgebraicClosure ℚ` belongs to some stage of `rigidTower p hp ε`. -/
private lemma rigidTower_covers (p : ℕ) (hp : p.Prime) (ε : ℕ → Bool)
    (x : AlgebraicClosure ℚ) : ∃ k : ℕ, x ∈ (rigidTower p hp ε k).F := by
  rcases enumAlgRat_surjective x with ⟨k, rfl⟩
  rcases rigidTower_step_props p hp ε k with ⟨_, _, hmem, _, _, _, _⟩
  exact ⟨k + 1, hmem⟩

/-- Continuous injective embedding `Multiplicative ℤ_[p] →* Gal(AlgebraicClosure ℚ / ℚ)` determined
by the branched rigid tower `rigidTower p hp.out ε`. -/
private noncomputable def rigidZpHom (p : ℕ) [hp : Fact p.Prime] (ε : ℕ → Bool) :
    Multiplicative (PadicInt p) →* (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
  let idx : ∀ x : AlgebraicClosure ℚ, {k : ℕ // x ∈ (rigidTower p hp.out ε k).F} :=
    fun x => Nonempty.some (nonempty_subtype.mpr (rigidTower_covers p hp.out ε x))
  let act : PadicInt p → AlgebraicClosure ℚ → AlgebraicClosure ℚ :=
    fun z x => (rigidStageAct p ε z (idx x).1 ⟨x, (idx x).2⟩).1
  have hact_at : ∀ (z : PadicInt p) (k : ℕ) (x : AlgebraicClosure ℚ)
      (hx : x ∈ (rigidTower p hp.out ε k).F),
      act z x = (rigidStageAct p ε z k ⟨x, hx⟩).1 := fun z k x hx => by
    rcases le_total (idx x).1 k with hle | hle
    · exact (rigidStageAct_compat p ε z hle (idx x).2 hx).symm
    · exact rigidStageAct_compat p ε z hle hx (idx x).2
  have hact_zero : ∀ x, act 0 x = x := fun x => by
    simp [act, rigidStageAct]
  have hact_comp : ∀ z₁ z₂ x, act (z₁ + z₂) x = act z₁ (act z₂ x) := fun z₁ z₂ x => by
    let k := (idx x).1
    have hx : x ∈ (rigidTower p hp.out ε k).F := (idx x).2
    have hy : act z₂ x ∈ (rigidTower p hp.out ε k).F := by
      rw [hact_at z₂ k x hx]
      exact (rigidStageAct p ε z₂ k ⟨x, hx⟩).2
    rw [hact_at (z₁ + z₂) k x hx, hact_at z₁ k (act z₂ x) hy, rigidStageAct_add]
    have heq : (⟨act z₂ x, hy⟩ : (rigidTower p hp.out ε k).F) =
        rigidStageAct p ε z₂ k ⟨x, hx⟩ := Subtype.ext (hact_at z₂ k x hx)
    rw [heq]
    rfl
  have hcommon : ∀ x y : AlgebraicClosure ℚ,
      ∃ k : ℕ, x ∈ (rigidTower p hp.out ε k).F ∧ y ∈ (rigidTower p hp.out ε k).F := fun x y => by
    let k := max (idx x).1 (idx y).1
    rcases (rigidTower_mono p hp.out ε).2 (le_max_left (idx x).1 (idx y).1) with ⟨hxk, _, _⟩
    rcases (rigidTower_mono p hp.out ε).2 (le_max_right (idx x).1 (idx y).1) with ⟨hyk, _, _⟩
    exact ⟨k, hxk (idx x).2, hyk (idx y).2⟩
  let toEquiv : PadicInt p → (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) := fun z =>
    { toFun := act z
      invFun := act (-z)
      left_inv := fun x => by rw [← hact_comp, neg_add_cancel, hact_zero]
      right_inv := fun x => by rw [← hact_comp, add_neg_cancel, hact_zero]
      map_mul' := fun x y => by
        rcases hcommon x y with ⟨k, hxk, hyk⟩
        rw [hact_at z k x hxk, hact_at z k y hyk,
          hact_at z k (x * y) ((rigidTower p hp.out ε k).F.mul_mem hxk hyk)]
        exact congrArg Subtype.val
          (map_mul (rigidStageAct p ε z k) ⟨x, hxk⟩ ⟨y, hyk⟩)
      map_add' := fun x y => by
        rcases hcommon x y with ⟨k, hxk, hyk⟩
        rw [hact_at z k x hxk, hact_at z k y hyk,
          hact_at z k (x + y) ((rigidTower p hp.out ε k).F.add_mem hxk hyk)]
        exact congrArg Subtype.val
          (map_add (rigidStageAct p ε z k) ⟨x, hxk⟩ ⟨y, hyk⟩)
      commutes' := fun q => by
        rw [hact_at z 0 (algebraMap ℚ _ q) ((rigidTower p hp.out ε 0).F.algebraMap_mem q)]
        exact congrArg Subtype.val ((rigidStageAct p ε z 0).commutes q) }
  { toFun := fun x => toEquiv (Multiplicative.toAdd x)
    map_one' := AlgEquiv.ext hact_zero
    map_mul' := fun x₁ x₂ => AlgEquiv.ext (hact_comp (Multiplicative.toAdd x₁)
      (Multiplicative.toAdd x₂)) }

private lemma rigidZpHom_apply (p : ℕ) [hp : Fact p.Prime] (ε : ℕ → Bool) (z : PadicInt p)
    (k : ℕ) (x : (rigidTower p hp.out ε k).F) :
    rigidZpHom p ε (Multiplicative.ofAdd z) x.1 = (rigidStageAct p ε z k x).1 := by
  dsimp only [rigidZpHom]
  rcases le_total
    (Nonempty.some (nonempty_subtype.mpr (rigidTower_covers p hp.out ε x.1))).1 k with hle | hle
  · exact (rigidStageAct_compat p ε z hle _ x.2).symm
  · exact rigidStageAct_compat p ε z hle x.2 _

private lemma rigidZpHom_continuous_and_injective (p : ℕ) [hp : Fact p.Prime] (ε : ℕ → Bool) :
    Continuous (rigidZpHom p ε) ∧ Function.Injective (rigidZpHom p ε) := by
  classical
  refine ⟨?_, ?_⟩
  · refine continuous_of_continuousAt_one (rigidZpHom p ε) (Filter.tendsto_def.mpr fun U hU => ?_)
    rw [map_one, krullTopology_mem_nhds_one_iff] at hU
    rcases hU with ⟨M, hMfin, hMU⟩
    have : FiniteDimensional ℚ M := hMfin
    let b := Module.Basis.ofVectorSpace ℚ M
    have : Finite (Module.Basis.ofVectorSpaceIndex ℚ M) := Module.Finite.finite_basis b
    let _ : Fintype (Module.Basis.ofVectorSpaceIndex ℚ M) := Fintype.ofFinite _
    let idxB : Module.Basis.ofVectorSpaceIndex ℚ M → ℕ := fun i =>
      (Nonempty.some (nonempty_subtype.mpr (rigidTower_covers p hp.out ε (b i : _)))).1
    have hidxB : ∀ i, (b i : AlgebraicClosure ℚ) ∈ (rigidTower p hp.out ε (idxB i)).F :=
      fun i => (Nonempty.some (nonempty_subtype.mpr (rigidTower_covers p hp.out ε (b i : _)))).2
    let K : ℕ := Finset.univ.sup idxB
    have hM_le : M ≤ (rigidTower p hp.out ε K).F := by
      let sub : Submodule ℚ M :=
        { carrier := {y : M | y.1 ∈ (rigidTower p hp.out ε K).F}
          zero_mem' := (rigidTower p hp.out ε K).F.zero_mem
          add_mem' := fun ha hb => (rigidTower p hp.out ε K).F.add_mem ha hb
          smul_mem' := fun q {a} ha => by
            change (q • a).1 ∈ (rigidTower p hp.out ε K).F
            rw [IntermediateField.coe_smul, Algebra.smul_def]
            exact (rigidTower p hp.out ε K).F.mul_mem
              ((rigidTower p hp.out ε K).F.algebraMap_mem q) ha }
      have htop : sub = ⊤ := top_unique (b.span_eq ▸ Submodule.span_le.mpr (by
        rintro _ ⟨i, rfl⟩
        rcases (rigidTower_mono p hp.out ε).2 (Finset.le_sup (f := idxB) (Finset.mem_univ i))
          with ⟨hle, _, _⟩
        exact hle (hidxB i)))
      exact fun y hy => show (⟨y, hy⟩ : M) ∈ sub from htop ▸ Submodule.mem_top
    set eK := (rigidTower p hp.out ε K).e
    let V : Set (Multiplicative (PadicInt p)) :=
      Multiplicative.toAdd ⁻¹' ((PadicInt.toZModPow (p := p) eK) ⁻¹' {0})
    have hVo : IsOpen V := (isOpen_padicInt_toZModPow_fiber p eK 0).preimage continuous_toAdd
    refine Filter.mem_of_superset (hVo.mem_nhds (by simp [V])) fun x hx => hMU ?_
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have h0 : PadicInt.toZModPow eK (Multiplicative.toAdd x) = 0 := hx
    have ha := rigidZpHom_apply p ε (Multiplicative.toAdd x) K ⟨y, hM_le hy⟩
    rw [ofAdd_toAdd] at ha
    change rigidZpHom p ε x y =
      (((rigidTower p hp.out ε K).g ^
        (PadicInt.toZModPow eK (Multiplicative.toAdd x)).val) ⟨y, hM_le hy⟩).1 at ha
    rw [h0, ZMod.val_zero, pow_zero, AlgEquiv.one_apply] at ha
    exact ha
  · intro x₁ x₂ heq
    have h1 : rigidZpHom p ε (x₁ * x₂⁻¹) = 1 := by rw [map_mul, map_inv, heq, mul_inv_cancel]
    set z : PadicInt p := Multiplicative.toAdd (x₁ * x₂⁻¹)
    have hmod : ∀ k : ℕ, PadicInt.toZModPow k z = 0 := by
      intro k
      set S := rigidTower p hp.out ε k
      have hact1 : rigidStageAct p ε z k = 1 := by
        ext y
        have ha := (rigidZpHom_apply p ε z k y).symm
        change (rigidStageAct p ε z k y).1 =
          rigidZpHom p ε (Multiplicative.ofAdd (Multiplicative.toAdd (x₁ * x₂⁻¹))) y.1 at ha
        rw [ofAdd_toAdd, h1, AlgEquiv.one_apply] at ha
        exact ha
      have hdvd : p ^ S.e ∣ (PadicInt.toZModPow S.e z).val := by
        have hd0 : orderOf S.g ∣ (PadicInt.toZModPow S.e z).val :=
          orderOf_dvd_of_pow_eq_one hact1
        rwa [S.ord] at hd0
      have hlt : (PadicInt.toZModPow S.e z).val < p ^ S.e := ZMod.val_lt _
      have hval0 : (PadicInt.toZModPow S.e z).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      have hzSe : PadicInt.toZModPow S.e z = 0 := ZMod.val_injective _ (by simpa using hval0)
      have hkle : k ≤ S.e := (rigidTower_mono p hp.out ε).1 k
      rw [← PadicInt.cast_toZModPow k S.e hkle z, hzSe, ZMod.cast_zero]
    have hz0 : z = 0 := by
      by_contra hnz
      have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hnz
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
        (inv_nonneg.mpr (by positivity)) (inv_lt_one_of_one_lt₀ hp1)
      rcases (Metric.tendsto_atTop.mp ht) ‖z‖ hpos with ⟨K, hK⟩
      have hmem : z ∈ Ideal.span {(p : PadicInt p) ^ K} := by
        rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, hmod K]
      have hle := (PadicInt.norm_le_pow_iff_mem_span_pow z K).mpr hmem
      have hlt := hK K (le_refl K)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (by positivity)) K)]
        at hlt
      rw [zpow_neg, zpow_natCast, ← inv_pow] at hle
      linarith
    exact mul_inv_eq_one.mp (Multiplicative.toAdd.injective hz0)

private noncomputable def rawZpSubgroup (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) :
    Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
  (rigidZpHom p ε).range

private lemma rawZpSubgroup_closed_iso_and_selfNormalizing (p : ℕ) [hp : Fact p.Prime]
    (ε : ℕ → Bool) :
    IsClosed (rawZpSubgroup p ε :
      Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ∧
    Nonempty (↥(rawZpSubgroup p ε) ≃ₜ* Multiplicative (PadicInt p)) ∧
    IsSelfNormalizingSubgroup (rawZpSubgroup p ε) ∧
    IsSelfCentralizingSubgroup (rawZpSubgroup p ε) := by
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := isAlgClosure_algClosureRat
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := isAlgebraic_algClosureRat
  have : IsGalois ℚ (AlgebraicClosure ℚ) := isGalois_algClosureRat
  let Ω := AlgebraicClosure ℚ
  have : IsGalois ℚ Ω := isGalois_algClosureRat
  set H := rawZpSubgroup p ε
  rcases rigidZpHom_continuous_and_injective p ε with ⟨hcont, hinj⟩
  have : CompactSpace (Multiplicative (PadicInt p)) :=
    inferInstanceAs (CompactSpace (PadicInt p))
  have : T2Space (Ω ≃ₐ[ℚ] Ω) := gal_t2Space ℚ (AlgebraicClosure ℚ)
  have : T2Space ↥H := inferInstance
  have hclosed : IsClosed (H : Set (Ω ≃ₐ[ℚ] Ω)) := by
    have hrng : (H : Set (Ω ≃ₐ[ℚ] Ω)) = Set.range (rigidZpHom p ε) := rfl
    rw [hrng]
    exact (isCompact_range hcont).isClosed
  let homRange : Multiplicative (PadicInt p) →* ↥H := (rigidZpHom p ε).rangeRestrict
  have hbij : Function.Bijective homRange :=
    ⟨fun a b h => hinj (congrArg Subtype.val h), (rigidZpHom p ε).rangeRestrict_surjective⟩
  have hcontR : Continuous homRange := Continuous.subtype_mk hcont _
  let eIso : ↥H ≃ₜ* Multiplicative (PadicInt p) :=
    (continuousMulEquivOfBijective homRange hbij hcontR).symm
  -- Restricting `H` to `(rigidTower p hp.out ε k).F` yields `Subgroup.zpowers S.g`.
  have hH_res : ∀ k : ℕ,
      let S := rigidTower p hp.out ε k
      have : IsGalois ℚ S.F := S.gal
      H.map (resToGalField S.F) = Subgroup.zpowers S.g := by
    intro k
    set S := rigidTower p hp.out ε k
    have : IsGalois ℚ S.F := S.gal
    have h1_res : resToGalField S.F (rigidZpHom p ε (Multiplicative.ofAdd 1)) = S.g := by
      ext x
      rw [resToGalField_val, rigidZpHom_apply]
      dsimp only [rigidStageAct]
      rcases Nat.eq_zero_or_pos S.e with he0 | hepos
      · have hg1 : S.g = 1 := orderOf_eq_one_iff.mp (by rw [S.ord, he0, pow_zero])
        change ((S.g ^ (PadicInt.toZModPow S.e 1).val) x).1 = (S.g x).1
        rw [hg1, one_pow]
      · have : Fact (1 < p ^ S.e) := ⟨one_lt_pow₀ hp.out.one_lt hepos.ne'⟩
        change ((S.g ^ (PadicInt.toZModPow S.e 1).val) x).1 = (S.g x).1
        rw [map_one, ZMod.val_one, pow_one]
    apply le_antisymm
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      have hreq : resToGalField S.F (rigidZpHom p ε x) =
          rigidStageAct p ε (Multiplicative.toAdd x) k := by
        ext y
        rw [resToGalField_val]
        simpa using rigidZpHom_apply p ε (Multiplicative.toAdd x) k y
      rw [hreq]
      exact ⟨((PadicInt.toZModPow S.e (Multiplicative.toAdd x)).val : ℤ), zpow_natCast _ _⟩
    · rw [Subgroup.zpowers_le]
      exact ⟨rigidZpHom p ε (Multiplicative.ofAdd 1), ⟨Multiplicative.ofAdd 1, rfl⟩, h1_res⟩
  -- Self-normalizing: compact inverse limit of stagewise normalizer collapse!
  have hselfN : IsSelfNormalizingSubgroup H := by
    apply le_antisymm _ Subgroup.le_normalizer
    intro τ hτ
    -- For every `k`, `τ` restricts on `S_k.F` to some `S_k.g ^ m`.
    have hτ_stage : ∀ k : ℕ, ∃ z : PadicInt p,
        ∀ x : (rigidTower p hp.out ε k).F,
          τ x.1 = rigidZpHom p ε (Multiplicative.ofAdd z) x.1 := by
      intro k
      set S := rigidTower p hp.out ε k
      set T := rigidTower p hp.out ε (k + 1)
      have : IsGalois ℚ T.F := T.gal
      rcases rigidTower_step_props p hp.out ε k with ⟨hST, _, _, _, _, hnorm, _⟩
      let hLft : T.F ≃ₐ[ℚ] T.F := resToGalField T.F τ
      have hhLft_norm :
          hLft ∈ Subgroup.normalizer (Subgroup.zpowers T.g : Set (T.F ≃ₐ[ℚ] T.F)) := by
        rw [← hH_res (k + 1), Subgroup.mem_normalizer_iff]
        intro u
        have hconj : ∀ ρ : Ω ≃ₐ[ℚ] Ω, ρ ∈ H ↔ τ * ρ * τ⁻¹ ∈ H :=
          Subgroup.mem_normalizer_iff.mp hτ
        refine ⟨fun ⟨σ', hσ', hEq⟩ => ?_, fun ⟨σ', hσ', hEq⟩ => ?_⟩
        · exact ⟨τ * σ' * τ⁻¹, (hconj σ').mp hσ', by
            simp only [map_mul, map_inv, hEq]; rfl⟩
        · refine ⟨τ⁻¹ * σ' * τ, (hconj (τ⁻¹ * σ' * τ)).mpr (by simpa [mul_assoc] using hσ'), ?_⟩
          have : resToGalField T.F (τ⁻¹ * σ' * τ) = hLft⁻¹ * resToGalField T.F σ' * hLft := by
            simp [hLft, map_mul, map_inv]
          rw [this, hEq]
          group
      rcases hnorm hLft hhLft_norm with ⟨m, hm⟩
      let z : PadicInt p := (m : PadicInt p)
      refine ⟨z, fun x => ?_⟩
      have hτx : τ x.1 = ((S.g ^ m) x).1 :=
        (resToGalField_val T.F τ ⟨x.1, hST x.2⟩).symm.trans (hm x)
      rw [hτx, rigidZpHom_apply]
      have hpow_eq : S.g ^ m = S.g ^ (PadicInt.toZModPow S.e (m : PadicInt p)).val := by
        have hmap : PadicInt.toZModPow S.e (m : PadicInt p) = (m : ZMod (p ^ S.e)) :=
          map_intCast _ m
        rw [hmap]
        have hdiv := (Int.mul_ediv_add_emod m ((p ^ S.e : ℕ) : ℤ)).symm
        have hval_cast : (((m : ZMod (p ^ S.e)).val : ℕ) : ℤ) = m % ((p ^ S.e : ℕ) : ℤ) :=
          ZMod.val_intCast m
        have hpow1 : S.g ^ (p ^ S.e) = 1 := S.ord ▸ pow_orderOf_eq_one S.g
        conv_lhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hpow1, one_zpow, one_mul,
          ← hval_cast, zpow_natCast]
      change ((S.g ^ m) x).1 = ((S.g ^ (PadicInt.toZModPow S.e (m : PadicInt p)).val) x).1
      rw [hpow_eq]
    -- Closed nonempty nested sets `C k ⊆ PadicInt p` have nonempty intersection by compactness.
    let C : ℕ → Set (PadicInt p) := fun k =>
      {z : PadicInt p | ∀ x : (rigidTower p hp.out ε k).F,
        τ x.1 = rigidZpHom p ε (Multiplicative.ofAdd z) x.1}
    have hC_closed : ∀ k : ℕ, IsClosed (C k) := by
      intro k
      set S := rigidTower p hp.out ε k
      have heq : C k = ⋂ x : S.F,
          {z : PadicInt p | τ x.1 = rigidZpHom p ε (Multiplicative.ofAdd z) x.1} := by
        ext z
        simp [C, S]
      rw [heq]
      refine isClosed_iInter fun x => ?_
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro z hz
      let W : Set (PadicInt p) :=
        (PadicInt.toZModPow (p := p) S.e) ⁻¹' {PadicInt.toZModPow S.e z}
      have hWo : IsOpen W := isOpen_padicInt_toZModPow_fiber p S.e _
      refine Filter.mem_of_superset (hWo.mem_nhds rfl) fun w hw hmem => hz ?_
      have hmw : PadicInt.toZModPow S.e w = PadicInt.toZModPow S.e z := hw
      have heqw : rigidZpHom p ε (Multiplicative.ofAdd w) x.1 =
          rigidZpHom p ε (Multiplicative.ofAdd z) x.1 := by
        rw [rigidZpHom_apply, rigidZpHom_apply]
        change ((S.g ^ (PadicInt.toZModPow S.e w).val) x).1 =
          ((S.g ^ (PadicInt.toZModPow S.e z).val) x).1
        rw [hmw]
      exact hmem.trans heqw
    have hC_anti : Antitone C := fun j k hjk z hz x => by
      rcases (rigidTower_mono p hp.out ε).2 hjk with ⟨hle, _, _⟩
      exact hz ⟨x.1, hle x.2⟩
    have hC_fip : ∀ s : Finset ℕ, (⋂ k ∈ s, C k).Nonempty := fun s => by
      let K := s.sup id
      rcases hτ_stage K with ⟨z, hz⟩
      exact ⟨z, Set.mem_iInter₂.mpr fun k hk => hC_anti (Finset.le_sup (f := id) hk) hz⟩
    rcases CompactSpace.iInter_nonempty hC_closed hC_fip with ⟨z, hz⟩
    refine ⟨Multiplicative.ofAdd z, ?_⟩
    ext x
    rcases rigidTower_covers p hp.out ε x with ⟨k, hxk⟩
    exact (Set.mem_iInter.mp hz k ⟨x, hxk⟩).symm
  have hselfC : IsSelfCentralizingSubgroup H :=
    le_trans (Subgroup.centralizer_le_normalizer (H : Set (Ω ≃ₐ[ℚ] Ω))) hselfN.le
  exact ⟨hclosed, ⟨eIso⟩, hselfN, hselfC⟩

private lemma rawZpSubgroup_not_conj (p : ℕ) [hp : Fact p.Prime] {ε₁ ε₂ : ℕ → Bool}
    (hne : ε₁ ≠ ε₂) (τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    (rawZpSubgroup p ε₁).map (MulAut.conj τ).toMonoidHom ≠ rawZpSubgroup p ε₂ := by
  classical
  -- Extract the least index `k` where `ε₁ k ≠ ε₂ k`.
  have hex : ∃ n : ℕ, ε₁ n ≠ ε₂ n := by
    by_contra hall
    exact hne (funext fun n => Classical.not_not.mp fun h => hall ⟨n, h⟩)
  have hleast : ∀ m : ℕ, ε₁ m ≠ ε₂ m →
      ∃ k : ℕ, ε₁ k ≠ ε₂ k ∧ ∀ j < k, ε₁ j = ε₂ j := by
    intro m
    refine Nat.strongRecOn m fun m ih hm => ?_
    by_cases hprev : ∃ j < m, ε₁ j ≠ ε₂ j
    · rcases hprev with ⟨j, hjm, hj⟩
      exact ih j hjm hj
    · exact ⟨m, hm, fun j hjm => Classical.not_not.mp fun hj => hprev ⟨j, hjm, hj⟩⟩
  rcases hex with ⟨m₀, hm₀⟩
  rcases hleast m₀ hm₀ with ⟨k, hk_ne, hk_prev⟩
  have hstage_eq : rigidTower p hp.out ε₁ k = rigidTower p hp.out ε₂ k := by
    have haux : ∀ r ≤ k, rigidTower p hp.out ε₁ r = rigidTower p hp.out ε₂ r := by
      intro r
      induction r with
      | zero => intro _; rfl
      | succ r ih =>
        intro hrk
        dsimp only [rigidTower]
        rw [ih (Nat.le_of_succ_le hrk), hk_prev r hrk]
    exact haux k le_rfl
  -- Compare cardinalities of the images under `resToGalField pre.E`!
  have hres_img : ∀ (ε : ℕ → Bool) (S₀ : RigidStage p hp.out),
      rigidTower p hp.out ε k = S₀ →
      have : IsGalois ℚ (rigidPreStep k S₀).E := (rigidPreStep k S₀).gal
      (rawZpSubgroup p ε).map (resToGalField (rigidPreStep k S₀).E) =
        Subgroup.zpowers
          (if ε k = false then (rigidPreStep k S₀).gRam else (rigidPreStep k S₀).gSplit) := by
    rintro ε _ rfl
    set S₀ := rigidTower p hp.out ε k
    set pre₀ := rigidPreStep k S₀
    have : IsGalois ℚ pre₀.E := pre₀.gal
    rcases rigidTower_step_props p hp.out ε k with ⟨_, hpreT, _, _, _, _, hbr⟩
    set T := rigidTower p hp.out ε (k + 1)
    have hres_z : ∀ z : PadicInt p,
        resToGalField pre₀.E (rigidZpHom p ε (Multiplicative.ofAdd z)) =
          (if ε k = false then pre₀.gRam else pre₀.gSplit) ^
            (PadicInt.toZModPow T.e z).val := by
      intro z
      have hpow_br : ∀ (n : ℕ) (x : pre₀.E),
          ((T.g ^ n) ⟨x.1, hpreT x.2⟩).1 =
            (((if ε k = false then pre₀.gRam else pre₀.gSplit) ^ n) x).1 := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ n ihn =>
          intro x
          rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply]
          have h1 : (T.g ^ n) ⟨x.1, hpreT x.2⟩ =
              ⟨(((if ε k = false then pre₀.gRam else pre₀.gSplit) ^ n) x).1,
                hpreT (((if ε k = false then pre₀.gRam else pre₀.gSplit) ^ n) x).2⟩ :=
            Subtype.ext (ihn x)
          rw [h1, hbr]
      ext x
      rw [resToGalField_val, rigidZpHom_apply p ε z (k + 1) ⟨x.1, hpreT x.2⟩]
      exact hpow_br _ x
    apply le_antisymm
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      have := hres_z (Multiplicative.toAdd x)
      rw [ofAdd_toAdd] at this
      rw [this]
      exact ⟨_, zpow_natCast _ _⟩
    · rw [Subgroup.zpowers_le]
      have hT_pos : 0 < T.e := by
        rcases rigidTower_step_props p hp.out ε k with ⟨_, _, _, hle, _, _, _⟩
        omega
      have : Fact (1 < p ^ T.e) := ⟨one_lt_pow₀ hp.out.one_lt hT_pos.ne'⟩
      refine ⟨rigidZpHom p ε (Multiplicative.ofAdd 1), ⟨Multiplicative.ofAdd 1, rfl⟩, ?_⟩
      rw [hres_z 1, map_one, ZMod.val_one, pow_one]
  set S := rigidTower p hp.out ε₁ k
  set pre := rigidPreStep k S
  have : FiniteDimensional ℚ pre.E := pre.fin
  have : IsGalois ℚ pre.E := pre.gal
  intro hconj_eq
  have himg := congrArg (Subgroup.map (resToGalField pre.E)) hconj_eq
  have hconj_map : ((rawZpSubgroup p ε₁).map (MulAut.conj τ).toMonoidHom).map
      (resToGalField pre.E) =
      ((rawZpSubgroup p ε₁).map (resToGalField pre.E)).map
        (MulAut.conj (resToGalField pre.E τ)).toMonoidHom := by
    ext g
    simp only [Subgroup.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
      exact ⟨resToGalField pre.E σ, ⟨σ, hσ, rfl⟩, by simp [MulAut.conj_apply, map_mul, map_inv]⟩
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
      exact ⟨τ * σ * τ⁻¹, ⟨σ, hσ, rfl⟩, by simp [MulAut.conj_apply, map_mul, map_inv]⟩
  rw [hconj_map, hres_img ε₁ S rfl, hres_img ε₂ S hstage_eq.symm] at himg
  have hcard1 : Nat.card ↥((Subgroup.zpowers
        (if ε₁ k = false then pre.gRam else pre.gSplit)).map
        (MulAut.conj (resToGalField pre.E τ)).toMonoidHom) =
      Nat.card ↥(Subgroup.zpowers (if ε₁ k = false then pre.gRam else pre.gSplit)) :=
    Nat.card_congr ((MulAut.conj (resToGalField pre.E τ)).subgroupMap _).symm.toEquiv
  have hcard_eq : orderOf (if ε₁ k = false then pre.gRam else pre.gSplit) =
      orderOf (if ε₂ k = false then pre.gRam else pre.gSplit) := by
    rw [← Nat.card_zpowers, ← Nat.card_zpowers, ← hcard1, himg]
  have hne_pow : p ^ (pre.eMid + 1) ≠ p ^ pre.eMid :=
    (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self pre.eMid)).ne'
  cases h1 : ε₁ k <;> cases h2 : ε₂ k
  · exact hk_ne (h1.trans h2.symm)
  · simp only [h1, h2, Bool.true_eq_false, ↓reduceIte, pre.ram_ord, pre.split_ord] at hcard_eq
    exact hne_pow hcard_eq
  · simp only [h1, h2, Bool.true_eq_false, ↓reduceIte, pre.ram_ord, pre.split_ord] at hcard_eq
    exact hne_pow hcard_eq.symm
  · exact hk_ne (h1.trans h2.symm)

/-- For every prime `p`, `AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ` admits a continuum-indexed
family of pairwise non-conjugate closed self-normalizing and self-centralizing `ℤ_[p]`-subgroups,
constructed via our branched twisted regular Kummer wreath-product tower. -/
theorem nonempty_selfNormalizingZpSubgroupFamily (p : ℕ) [Fact p.Prime] :
    Nonempty
      { H : (ℕ → Bool) → Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) //
        (∀ ε : ℕ → Bool,
          IsClosed (H ε : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ∧
          Nonempty (↥(H ε) ≃ₜ* Multiplicative (PadicInt p)) ∧
          IsSelfNormalizingSubgroup (H ε) ∧
          IsSelfCentralizingSubgroup (H ε)) ∧
        ∀ ε₁ ε₂ : ℕ → Bool, ε₁ ≠ ε₂ →
          ∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
            (H ε₁).map (MulAut.conj τ).toMonoidHom ≠ H ε₂ } :=
  ⟨⟨rawZpSubgroup p, rawZpSubgroup_closed_iso_and_selfNormalizing p,
    fun _ _ hne τ => rawZpSubgroup_not_conj p hne τ⟩⟩

/-- The closed self-normalizing `ℤ_[p]`-subgroup `H_{p, ε}` of
`AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ` constructed via our branched twisted regular Kummer
wreath-product tower for a prime `p` and branch sequence `ε : ℕ → Bool`. -/
noncomputable def selfNormalizingZpSubgroup (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) :
    Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
  (Nonempty.some (nonempty_selfNormalizingZpSubgroupFamily p)).1 ε

/-- The rigid perfect algebraic field `L_{p, ε} = (AlgebraicClosure ℚ)^{H_{p, ε}}`, parameterized
by a prime `p` and branch sequence `ε : ℕ → Bool`. -/
noncomputable def rigidZpField (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) :
    IntermediateField ℚ (AlgebraicClosure ℚ) :=
  IntermediateField.fixedField (selfNormalizingZpSubgroup p ε)

/-- Closedness, `ℤ_[p]`-isomorphism, self-normalizer equality `N(H_{p, ε}) = H_{p, ε}`, and
self-centralizer equality `C(H_{p, ε}) ≤ H_{p, ε}` for every prime `p` and every `ε : ℕ → Bool`. -/
theorem selfNormalizingZpSubgroup_closed_iso_and_selfNormalizing (p : ℕ) [Fact p.Prime]
    (ε : ℕ → Bool) :
    IsClosed (selfNormalizingZpSubgroup p ε :
      Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) ∧
    Nonempty (↥(selfNormalizingZpSubgroup p ε) ≃ₜ* Multiplicative (PadicInt p)) ∧
    IsSelfNormalizingSubgroup (selfNormalizingZpSubgroup p ε) ∧
    IsSelfCentralizingSubgroup (selfNormalizingZpSubgroup p ε) :=
  (Nonempty.some (nonempty_selfNormalizingZpSubgroupFamily p)).2.1 ε

/-- Distinct branch sequences `ε₁ ≠ ε₂` produce non-conjugate self-normalizing `ℤ_[p]`-subgroups
of `AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ`. -/
theorem selfNormalizingZpSubgroup_not_conj (p : ℕ) [Fact p.Prime] {ε₁ ε₂ : ℕ → Bool}
    (hne : ε₁ ≠ ε₂) (τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    (selfNormalizingZpSubgroup p ε₁).map (MulAut.conj τ).toMonoidHom ≠
      selfNormalizingZpSubgroup p ε₂ :=
  (Nonempty.some (nonempty_selfNormalizingZpSubgroupFamily p)).2.2 ε₁ ε₂ hne τ

/-- Every `rigidZpField p ε` is a countable perfect field of characteristic `0` whose absolute
Galois group is topologically isomorphic to `Multiplicative (PadicInt p)`. -/
theorem rigidZpField_hasZpAbsoluteGaloisGroup (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) :
    HasZpAbsoluteGaloisGroup p ↥(rigidZpField p ε) ∧
    Countable ↥(rigidZpField p ε) ∧
    PerfectField ↥(rigidZpField p ε) := by
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := isAlgClosure_algClosureRat
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := isAlgebraic_algClosureRat
  have : IsGalois ℚ (AlgebraicClosure ℚ) := isGalois_algClosureRat
  let Ω := AlgebraicClosure ℚ
  have : IsGalois ℚ Ω := isGalois_algClosureRat
  set H := selfNormalizingZpSubgroup p ε
  set L := rigidZpField p ε
  rcases selfNormalizingZpSubgroup_closed_iso_and_selfNormalizing p ε with
    ⟨hclosed, ⟨eH⟩, _, _⟩
  have hfix : L.fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hclosed⟩
  have : Algebra.IsAlgebraic ↥L Ω := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := ↥L) (A := Ω)
  have : IsAlgClosure ↥L Ω :=
    { isAlgClosed := inferInstance
      isAlgebraic := inferInstance }
  have hfieldRange : (IsScalarTower.toAlgHom ℚ ↥L Ω).fieldRange = L := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hfix' : (IsScalarTower.toAlgHom ℚ ↥L Ω).fieldRange.fixingSubgroup = H := by
    rw [hfieldRange, hfix]
  let eGal : Field.absoluteGaloisGroup ↥L ≃ₜ* Multiplicative (PadicInt p) :=
    (((absGaloisGroupEquiv ↥L Ω).trans (galTowerTopEquiv ℚ ↥L Ω)).trans
      { (MulEquiv.subgroupCongr hfix') with
        continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
        continuous_invFun := Continuous.subtype_mk continuous_subtype_val _ }).trans eH
  have hcntΩ : Countable Ω :=
    Function.Surjective.countable enumAlgRat_surjective
  have hcntL : Countable ↥L :=
    Function.Injective.countable (Subtype.val_injective : Function.Injective (Subtype.val : ↥L → Ω))
  exact ⟨⟨eGal⟩, hcntL, inferInstance⟩

/-- Any ring isomorphism `φ : ↥E₁ ≃+* ↥E₂` between intermediate fields of `AlgebraicClosure ℚ / ℚ`
extends to an ambient automorphism `τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ` satisfying
`τ x.1 = (φ x).1` for every `x : ↥E₁`, hence conjugating `E₁.fixingSubgroup` onto
`E₂.fixingSubgroup`. -/
private lemma extend_ringEquiv_to_galRat (E₁ E₂ : IntermediateField ℚ (AlgebraicClosure ℚ))
    (φ : ↥E₁ ≃+* ↥E₂) :
    ∃ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      (∀ x : ↥E₁, τ x.1 = (φ x).1) ∧
      E₁.fixingSubgroup.map (MulAut.conj τ).toMonoidHom = E₂.fixingSubgroup := by
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := isAlgClosure_algClosureRat
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := isAlgebraic_algClosureRat
  have : IsGalois ℚ (AlgebraicClosure ℚ) := isGalois_algClosureRat
  let Ω := AlgebraicClosure ℚ
  have : IsGalois ℚ Ω := isGalois_algClosureRat
  have : Algebra.IsAlgebraic ↥E₁ Ω := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := ↥E₁) (A := Ω)
  have : Algebra.IsAlgebraic ↥E₂ Ω := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := ↥E₂) (A := Ω)
  have hcl₁ : IsAlgClosure ↥E₁ Ω :=
    { isAlgClosed := inferInstance, isAlgebraic := inferInstance }
  have hcl₂ : IsAlgClosure ↥E₂ Ω :=
    { isAlgClosed := inferInstance, isAlgebraic := inferInstance }
  -- Use `IsAlgClosure.equivOfEquiv Ω Ω φ`!
  let τRing : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω φ
  have hτ_ext : ∀ x : ↥E₁, τRing x.1 = (φ x).1 :=
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω φ
  let τ : Ω ≃ₐ[ℚ] Ω :=
    { τRing with
      commutes' := fun q => by
        have h1 := hτ_ext (algebraMap ℚ ↥E₁ q)
        have hφq : φ (algebraMap ℚ ↥E₁ q) = algebraMap ℚ ↥E₂ q := map_ratCast φ q
        rw [hφq] at h1
        exact h1 }
  refine ⟨τ, hτ_ext, ?_⟩
  ext ρ
  simp only [Subgroup.mem_map, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩ y hy
    rcases φ.surjective ⟨y, hy⟩ with ⟨x, hx⟩
    have hyx : y = τ x.1 := (congrArg Subtype.val hx).symm.trans (hτ_ext x).symm
    rw [hyx]
    change τ (σ (τ.symm (τ x.1))) = τ x.1
    rw [AlgEquiv.symm_apply_apply, hσ x.1 x.2]
  · intro hρ
    refine ⟨τ⁻¹ * ρ * τ, fun x hx => ?_, by
      change τ * (τ⁻¹ * ρ * τ) * τ⁻¹ = ρ
      group⟩
    change τ.symm (ρ (τ x)) = x
    have h1 : τ x = (φ ⟨x, hx⟩).1 := hτ_ext ⟨x, hx⟩
    rw [h1, hρ _ (φ ⟨x, hx⟩).2, ← h1, AlgEquiv.symm_apply_apply]

/-- Every `rigidZpField p ε` is automorphism-rigid: `Aut(rigidZpField p ε) = {1}`. -/
theorem rigidZpField_isAutomorphismRigid (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) :
    IsAutomorphismRigid ↥(rigidZpField p ε) := by
  intro φ
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := isAlgClosure_algClosureRat
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := isAlgebraic_algClosureRat
  have : IsGalois ℚ (AlgebraicClosure ℚ) := isGalois_algClosureRat
  rcases selfNormalizingZpSubgroup_closed_iso_and_selfNormalizing p ε with
    ⟨hclosed, _, hselfN, _⟩
  have hfix : (rigidZpField p ε).fixingSubgroup = selfNormalizingZpSubgroup p ε :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨selfNormalizingZpSubgroup p ε, hclosed⟩
  rcases extend_ringEquiv_to_galRat (rigidZpField p ε) (rigidZpField p ε) φ with
    ⟨τ, hτ_ext, hconj⟩
  rw [hfix] at hconj
  have hτ_norm : τ ∈ Subgroup.normalizer (selfNormalizingZpSubgroup p ε : Set _) := by
    rw [Subgroup.mem_normalizer_iff]
    intro σ
    refine ⟨fun hσ => hconj ▸ ⟨σ, hσ, rfl⟩, fun hσ => ?_⟩
    rcases hconj.symm ▸ hσ with ⟨σ', hσ', heq⟩
    have hce : τ * σ' * τ⁻¹ = τ * σ * τ⁻¹ := heq
    have h1 : σ = σ' := by
      have h2 : τ⁻¹ * (τ * σ' * τ⁻¹) * τ = τ⁻¹ * (τ * σ * τ⁻¹) * τ := by rw [hce]
      simpa [mul_assoc] using h2.symm
    exact h1 ▸ hσ'
  have hτH : τ ∈ (rigidZpField p ε).fixingSubgroup := hfix.symm ▸ (hselfN.le hτ_norm)
  rw [IntermediateField.mem_fixingSubgroup_iff] at hτH
  exact RingEquiv.ext fun x => Subtype.ext ((hτ_ext x).symm.trans (hτH x.1 x.2))

/-- Distinct branch sequences `ε₁ ≠ ε₂` produce non-isomorphic fields `rigidZpField p ε₁` and
`rigidZpField p ε₂` (yielding a continuum `(ℕ → Bool)` of pairwise non-isomorphic counterexamples
for every prime `p`). -/
theorem rigidZpField_nonisomorphic_continuum (p : ℕ) [Fact p.Prime] {ε₁ ε₂ : ℕ → Bool}
    (hne : ε₁ ≠ ε₂) :
    IsEmpty (↥(rigidZpField p ε₁) ≃+* ↥(rigidZpField p ε₂)) := by
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := isAlgClosure_algClosureRat
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := isAlgebraic_algClosureRat
  have : IsGalois ℚ (AlgebraicClosure ℚ) := isGalois_algClosureRat
  refine ⟨fun φ => ?_⟩
  rcases selfNormalizingZpSubgroup_closed_iso_and_selfNormalizing p ε₁ with ⟨hcl₁, _, _, _⟩
  rcases selfNormalizingZpSubgroup_closed_iso_and_selfNormalizing p ε₂ with ⟨hcl₂, _, _, _⟩
  rcases extend_ringEquiv_to_galRat (rigidZpField p ε₁) (rigidZpField p ε₂) φ with
    ⟨τ, _, hconj⟩
  have hf₁ : (rigidZpField p ε₁).fixingSubgroup = selfNormalizingZpSubgroup p ε₁ :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨selfNormalizingZpSubgroup p ε₁, hcl₁⟩
  have hf₂ : (rigidZpField p ε₂).fixingSubgroup = selfNormalizingZpSubgroup p ε₂ :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨selfNormalizingZpSubgroup p ε₂, hcl₂⟩
  rw [hf₁, hf₂] at hconj
  exact selfNormalizingZpSubgroup_not_conj p hne τ hconj

/-- Strong maximal-subfield rigidity of `rigidZpField p ε`: `L = rigidZpField p ε` has no proper
subfield `K` with `IsGalois ↥K ↥L`, and no proper subfield `K` whose absolute Galois group
`Field.absoluteGaloisGroup ↥K` is abelian. -/
theorem rigidZpField_no_proper_galois_or_abelian_subfield (p : ℕ) [Fact p.Prime]
    (ε : ℕ → Bool) :
    (∀ K : Subfield ↥(rigidZpField p ε), IsGalois ↥K ↥(rigidZpField p ε) → K = ⊤) ∧
    (∀ K : Subfield ↥(rigidZpField p ε),
      (∀ σ τ : Field.absoluteGaloisGroup ↥K, σ * τ = τ * σ) → K = ⊤) := by
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := isAlgClosure_algClosureRat
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := isAlgebraic_algClosureRat
  have : IsGalois ℚ (AlgebraicClosure ℚ) := isGalois_algClosureRat
  let Ω := AlgebraicClosure ℚ
  have : IsGalois ℚ Ω := isGalois_algClosureRat
  set H := selfNormalizingZpSubgroup p ε
  set L := rigidZpField p ε
  rcases selfNormalizingZpSubgroup_closed_iso_and_selfNormalizing p ε with
    ⟨hclosed, _, hselfN, hselfC⟩
  have hfixL : L.fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hclosed⟩
  -- Map any subfield `K : Subfield ↥L` to an intermediate field `KΩ : IntermediateField ℚ Ω`.
  let toIF : Subfield ↥L → IntermediateField ℚ Ω := fun K =>
    { (K.map L.val.toRingHom) with
      algebraMap_mem' := fun q => ⟨algebraMap ℚ ↥L q, by
        change (q : ↥L) ∈ K
        rw [← Rat.num_div_den q, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
        exact div_mem (K.intCast_mem q.num) (natCast_mem K q.den), rfl⟩ }
  have htoIF_le : ∀ K : Subfield ↥L, toIF K ≤ L := by
    rintro K _ ⟨x, _, rfl⟩
    exact x.2
  have heq_top_of_fix : ∀ K : Subfield ↥L, (toIF K).fixingSubgroup ≤ H → K = ⊤ := by
    intro K hle
    have hEq_fix : (toIF K).fixingSubgroup = L.fixingSubgroup :=
      le_antisymm (hfixL.symm ▸ hle) (IntermediateField.fixingSubgroup_antitone (htoIF_le K))
    have hEq_IF : toIF K = L := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (toIF K), hEq_fix,
        InfiniteGalois.fixedField_fixingSubgroup L]
    refine top_unique fun x _ => ?_
    have hx : x.1 ∈ toIF K := hEq_IF.symm ▸ x.2
    rcases hx with ⟨y, hyK, hyx⟩
    have hy_eq : y = x := Subtype.ext hyx
    exact hy_eq ▸ hyK
  refine ⟨fun K hgal => ?_, fun K hab => ?_⟩
  · refine heq_top_of_fix K fun τ hτ => hselfN.le ?_
    -- Use `IsGalois ↥K ↥L`: every `x ∈ L` has minimal polynomial over `↥K` splitting into roots in
    -- `L`, so every `τ ∈ (toIF K).fixingSubgroup` (and `τ⁻¹`) maps `L` into `L`!
    have hstab_one : ∀ ρ : Ω ≃ₐ[ℚ] Ω, ρ ∈ (toIF K).fixingSubgroup → ∀ x ∈ L, ρ x ∈ L := by
      intro ρ hρ x hx
      rw [IntermediateField.mem_fixingSubgroup_iff] at hρ
      have : IsGalois ↥K ↥L := hgal
      let P : Polynomial ↥K := minpoly ↥K (⟨x, hx⟩ : ↥L)
      have hP_splits : (P.map (algebraMap ↥K ↥L)).Splits :=
        @Normal.splits ↥K ↥L _ _ _ hgal.to_normal (⟨x, hx⟩ : ↥L)
      have hP_ne0 : P.map (algebraMap ↥K ↥L) ≠ 0 :=
        Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (⟨x, hx⟩ : ↥L)))
      let incKL : ↥K →+* Ω := L.val.toRingHom.comp K.subtype
      have hρ_fix_K : ∀ c : ↥K, ρ (incKL c) = incKL c :=
        fun c => hρ c.1.1 ⟨c.1, c.2, rfl⟩
      have hrtL : Polynomial.eval₂ incKL x P = 0 := by
        have h0 := congrArg (L.val.toRingHom) (minpoly.aeval ↥K (⟨x, hx⟩ : ↥L))
        rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at h0
        exact h0
      have hrt_ρx : (P.map incKL).IsRoot (ρ x) := by
        rw [Polynomial.IsRoot.def, Polynomial.eval_map]
        have h1 := congrArg ρ.toRingHom hrtL
        rw [map_zero, Polynomial.hom_eval₂] at h1
        have hcomp : ρ.toRingHom.comp incKL = incKL := RingHom.ext hρ_fix_K
        rwa [hcomp] at h1
      have hmap_eq : P.map incKL = (P.map (algebraMap ↥K ↥L)).map L.val.toRingHom := by
        rw [Polynomial.map_map]
        rfl
      have hmem_map : ρ x ∈ ((P.map (algebraMap ↥K ↥L)).map L.val.toRingHom).roots := by
        rw [← hmap_eq,
          Polynomial.mem_roots (hmap_eq ▸ Polynomial.map_ne_zero hP_ne0)]
        exact hrt_ρx
      have hroots_eq : ((P.map (algebraMap ↥K ↥L)).map L.val.toRingHom).roots =
          (P.map (algebraMap ↥K ↥L)).roots.map L.val.toRingHom :=
        (Polynomial.roots_map_of_injective_of_card_eq_natDegree L.val.injective
          hP_splits.natDegree_eq_card_roots.symm).symm
      rw [hroots_eq, Multiset.mem_map] at hmem_map
      rcases hmem_map with ⟨u, _, hu⟩
      exact hu ▸ u.2
    have hstab : ∀ x ∈ L, τ x ∈ L ∧ τ⁻¹ x ∈ L :=
      fun x hx => ⟨hstab_one τ hτ x hx, hstab_one τ⁻¹ ((toIF K).fixingSubgroup.inv_mem hτ) x hx⟩
    have hnorm : τ ∈ Subgroup.normalizer (L.fixingSubgroup : Set (Ω ≃ₐ[ℚ] Ω)) := by
      rw [Subgroup.mem_normalizer_iff]
      intro σ
      simp only [IntermediateField.mem_fixingSubgroup_iff]
      refine ⟨fun hσ x hx => ?_, fun hσ x hx => ?_⟩
      · change τ (σ (τ⁻¹ x)) = x
        rw [hσ (τ⁻¹ x) (hstab x hx).2]
        exact τ.apply_symm_apply x
      · have := hσ (τ x) (hstab x hx).1
        change τ (σ (τ.symm (τ x))) = τ x at this
        rw [τ.symm_apply_apply] at this
        exact τ.injective this
    rwa [hfixL] at hnorm
  · refine heq_top_of_fix K fun τ hτ => hselfC ?_
    -- Transport commutativity from `Field.absoluteGaloisGroup ↥K` to `(toIF K).fixingSubgroup`
    -- via `IsAlgClosure.equivOfEquiv Ω (AlgebraicClosure ↥K)`!
    let eKIF : ↥(toIF K) ≃+* ↥K :=
      { toFun := fun z => ⟨⟨z.1, htoIF_le K z.2⟩, by
          rcases z.2 with ⟨u, huK, huz⟩
          have : u = ⟨z.1, htoIF_le K z.2⟩ := Subtype.ext huz
          exact this ▸ huK⟩
        invFun := fun c => ⟨c.1.1, ⟨c.1, c.2, rfl⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    have : Algebra.IsAlgebraic ↥(toIF K) Ω :=
      Algebra.IsAlgebraic.tower_top (K := ℚ) (L := ↥(toIF K)) (A := Ω)
    have : IsAlgClosure ↥(toIF K) Ω :=
      { isAlgClosed := inferInstance, isAlgebraic := inferInstance }
    let eΩ : Ω ≃+* AlgebraicClosure ↥K :=
      IsAlgClosure.equivOfEquiv Ω (AlgebraicClosure ↥K) eKIF
    have heΩ : ∀ z : ↥(toIF K), eΩ z.1 = algebraMap ↥K (AlgebraicClosure ↥K) (eKIF z) :=
      IsAlgClosure.equivOfEquiv_algebraMap Ω (AlgebraicClosure ↥K) eKIF
    have heΩs : ∀ c : ↥K, eΩ.symm (algebraMap ↥K (AlgebraicClosure ↥K) c) = (eKIF.symm c).1 :=
      IsAlgClosure.equivOfEquiv_symm_algebraMap Ω (AlgebraicClosure ↥K) eKIF
    let toAbsK : (Ω ≃ₐ[↥(toIF K)] Ω) →* Field.absoluteGaloisGroup ↥K :=
      { toFun := fun α =>
          { (eΩ.symm.trans (α.toRingEquiv.trans eΩ)) with
            commutes' := fun c => by
              change eΩ (α (eΩ.symm (algebraMap ↥K _ c))) = algebraMap ↥K _ c
              rw [heΩs, show α (eKIF.symm c).1 = (eKIF.symm c).1 from α.commutes (eKIF.symm c),
                heΩ, eKIF.apply_symm_apply] }
        map_one' := AlgEquiv.ext fun w => eΩ.apply_symm_apply w
        map_mul' := fun α β => AlgEquiv.ext fun w => by
          change eΩ (α (β (eΩ.symm w))) = eΩ (α (eΩ.symm (eΩ (β (eΩ.symm w)))))
          rw [eΩ.symm_apply_apply] }
    have htoAbs_inj : Function.Injective toAbsK := fun α β h =>
      AlgEquiv.ext fun z => eΩ.injective (by
        have hz := AlgEquiv.congr_fun h (eΩ z)
        change eΩ (α (eΩ.symm (eΩ z))) = eΩ (β (eΩ.symm (eΩ z))) at hz
        rwa [eΩ.symm_apply_apply] at hz)
    rw [Subgroup.mem_centralizer_iff]
    intro σ hσ
    have hσK : σ ∈ (toIF K).fixingSubgroup :=
      IntermediateField.fixingSubgroup_antitone (htoIF_le K) (hfixL.symm ▸ hσ)
    rw [IntermediateField.mem_fixingSubgroup_iff] at hτ hσK
    let τK : Ω ≃ₐ[↥(toIF K)] Ω := { τ.toRingEquiv with commutes' := fun z => hτ z.1 z.2 }
    let σK : Ω ≃ₐ[↥(toIF K)] Ω := { σ.toRingEquiv with commutes' := fun z => hσK z.1 z.2 }
    have hc : σK * τK = τK * σK := htoAbs_inj (by rw [map_mul, map_mul, hab])
    exact AlgEquiv.ext fun x => AlgEquiv.congr_fun hc x

/-- Every `rigidZpField p ε` contains no quasi-finite subfield at all (even without assuming
algebraicity of the extension), fails `AdmitsAlgebraicQuasiFiniteSubfield`, and has singleton
procyclic descent spectrum `{{p}}`. -/
theorem rigidZpField_no_quasiFinite_subfield_and_spectrum (p : ℕ) [hp : Fact p.Prime]
    (ε : ℕ → Bool) :
    (¬ ∃ K : Subfield ↥(rigidZpField p ε), IsQuasiFiniteField ↥K) ∧
    ¬ AdmitsAlgebraicQuasiFiniteSubfield ↥(rigidZpField p ε) ∧
    ProcyclicDescentSpectrum ↥(rigidZpField p ε) = {({p} : Set ℕ)} := by
  set L := rigidZpField p ε
  rcases rigidZpField_hasZpAbsoluteGaloisGroup p ε with ⟨hZp, _, _⟩
  rcases hZp with ⟨φL⟩
  have hab_top := (rigidZpField_no_proper_galois_or_abelian_subfield p ε).2
  -- Any subfield `K = ⊤` has `Field.absoluteGaloisGroup ↥K ≃* Multiplicative ℤ_[p]`.
  have htop_gal : ∀ K : Subfield ↥L, K = ⊤ →
      Nonempty (Multiplicative (PadicInt p) ≃* Field.absoluteGaloisGroup ↥K) := by
    rintro _ rfl
    let eTL : ↥(⊤ : Subfield ↥L) ≃+* ↥L := Subfield.topEquiv
    let eΩ : AlgebraicClosure ↥(⊤ : Subfield ↥L) ≃+* AlgebraicClosure ↥L :=
      IsAlgClosure.equivOfEquiv _ _ eTL
    have heΩ : ∀ c : ↥(⊤ : Subfield ↥L),
        eΩ (algebraMap _ _ c) = algebraMap ↥L _ (eTL c) :=
      IsAlgClosure.equivOfEquiv_algebraMap _ _ eTL
    have heΩs : ∀ x : ↥L,
        eΩ.symm (algebraMap ↥L _ x) = algebraMap ↥(⊤ : Subfield ↥L) _ (eTL.symm x) :=
      IsAlgClosure.equivOfEquiv_symm_algebraMap _ _ eTL
    let eTop : (AlgebraicClosure ↥L ≃ₐ[↥L] AlgebraicClosure ↥L) ≃*
        (AlgebraicClosure ↥(⊤ : Subfield ↥L) ≃ₐ[↥(⊤ : Subfield ↥L)]
          AlgebraicClosure ↥(⊤ : Subfield ↥L)) :=
      { toFun := fun σ =>
          { (eΩ.trans (σ.toRingEquiv.trans eΩ.symm)) with
            commutes' := fun c => by
              change eΩ.symm (σ (eΩ (algebraMap _ _ c))) = algebraMap _ _ c
              rw [heΩ, σ.commutes, heΩs, eTL.symm_apply_apply] }
        invFun := fun τ =>
          { (eΩ.symm.trans (τ.toRingEquiv.trans eΩ)) with
            commutes' := fun x => by
              change eΩ (τ (eΩ.symm (algebraMap _ _ x))) = algebraMap _ _ x
              rw [heΩs, τ.commutes, heΩ, eTL.apply_symm_apply] }
        left_inv := fun σ => AlgEquiv.ext fun w => by
          change eΩ (eΩ.symm (σ (eΩ (eΩ.symm w)))) = σ w
          rw [eΩ.apply_symm_apply, eΩ.apply_symm_apply]
        right_inv := fun τ => AlgEquiv.ext fun z => by
          change eΩ.symm (eΩ (τ (eΩ.symm (eΩ z)))) = τ z
          rw [eΩ.symm_apply_apply, eΩ.symm_apply_apply]
        map_mul' := fun σ τ => AlgEquiv.ext fun z => by
          change eΩ.symm (σ (τ (eΩ z))) = eΩ.symm (σ (eΩ (eΩ.symm (τ (eΩ z)))))
          rw [eΩ.apply_symm_apply] }
    exact ⟨φL.symm.toMulEquiv.trans eTop⟩
  have hno_qf : ¬ ∃ K : Subfield ↥L, IsQuasiFiniteField ↥K := by
    rintro ⟨K, ⟨φK⟩⟩
    have hKtop : K = ⊤ := hab_top K fun σ τ =>
      φK.injective (by rw [map_mul, map_mul, mul_comm])
    rcases htop_gal K hKtop with ⟨eLK⟩
    exact (not_nonempty_zp_mulEquiv_zhat p).false (eLK.trans φK.toMulEquiv)
  have hno_alg : ¬ AdmitsAlgebraicQuasiFiniteSubfield ↥L :=
    fun ⟨K, _, hK⟩ => hno_qf ⟨K, hK⟩
  have hspec : ProcyclicDescentSpectrum ↥L = {({p} : Set ℕ)} := by
    ext S
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hS => ?_, fun hS => hS.symm ▸
      (procyclicDescentSpectrum_downward_closed p ↥L ⟨φL⟩).1⟩
    have hpS : p ∈ S := (procyclicDescentSpectrum_downward_closed p ↥L ⟨φL⟩).2.1 S hS
    rcases hS with ⟨hSpr, K, _, ⟨φS⟩⟩
    have hKtop : K = ⊤ := hab_top K fun σ τ =>
      φS.injective (by rw [map_mul, map_mul, mul_comm])
    rcases htop_gal K hKtop with ⟨eLK⟩
    let eSingle : Multiplicative (ProcyclicProduct ({p} : Set ℕ)) ≃* Multiplicative (PadicInt p) :=
      { toFun := fun y => Multiplicative.ofAdd (Multiplicative.toAdd y ⟨p, hp.out, rfl⟩)
        invFun := fun x => Multiplicative.ofAdd fun r =>
          padicCast (Set.mem_singleton_iff.mp r.2.2).symm (Multiplicative.toAdd x)
        left_inv := fun y => by
          apply Multiplicative.toAdd.injective
          funext ⟨r, _, hr⟩
          cases hr
          rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    ext q
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hqS => ?_, fun hqp => hqp.symm ▸ hpS⟩
    by_contra hqp
    exact (not_nonempty_procyclicProduct_mulEquiv (hSpr q hqS)
      (by simpa using hqp) hqS).false ((eSingle.trans eLK).trans φS.toMulEquiv)
  exact ⟨hno_qf, hno_alg, hspec⟩

/-- Uniform all-prime counterexample theorem for MathOverflow 388593: for every prime `p`, there
exists a continuum family `L : (ℕ → Bool) → Type` of pairwise non-isomorphic countable perfect
fields of characteristic `0` such that each `L ε` has absolute Galois group topologically
isomorphic to `Multiplicative (PadicInt p)`, is automorphism-rigid, has singleton procyclic descent
spectrum `{{p}}`, and contains no quasi-finite subfield whatsoever. -/
theorem all_primes_counterexample_mo388593 (p : ℕ) [Fact p.Prime] :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : PerfectField L) (_ : Countable L),
      HasZpAbsoluteGaloisGroup p L ∧
      IsAutomorphismRigid L ∧
      (¬ ∃ K : Subfield L, IsQuasiFiniteField ↥K) ∧
      ¬ AdmitsAlgebraicQuasiFiniteSubfield L ∧
      ProcyclicDescentSpectrum L = {({p} : Set ℕ)} := by
  let L : Type := ↥(rigidZpField p (fun _ => false))
  rcases rigidZpField_hasZpAbsoluteGaloisGroup p (fun _ => false) with ⟨hZp, hcnt, hperf⟩
  rcases rigidZpField_no_quasiFinite_subfield_and_spectrum p (fun _ => false) with
    ⟨hno, hno_alg, hspec⟩
  exact ⟨L, inferInstance, inferInstance, hperf, hcnt, hZp,
    rigidZpField_isAutomorphismRigid p (fun _ => false), hno, hno_alg, hspec⟩

/-- Complete refutation of the universal claim in MathOverflow question 388593. -/
theorem not_every_zp_field_has_quasiFinite_subfield :
    ¬ (∀ (L : Type) [Field L] [PerfectField L] (p : ℕ) [Fact p.Prime],
      Nonempty (Field.absoluteGaloisGroup L ≃ₜ* Multiplicative (PadicInt p)) →
        ∃ K : Subfield L,
          Algebra.IsAlgebraic (↥K) L ∧
            IsQuasiFiniteField K) := by
  intro hall
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases all_primes_counterexample_mo388593 2 with
    ⟨L, hF, _, hP, _, hZp, _, _, hno_alg, _⟩
  exact hno_alg (@hall L hF hP 2 this hZp)

/-! ### Part V: Complete positive-side dichotomy in prime and zero characteristics -/

/-- Chinese Remainder Theorem projection `ZHat → ZMod n` (`n ≠ 0`), uniquely characterized by
reducing the `r`-th coordinate modulo `r ^ (n.factorization r)` for every prime `r ∣ n`. -/
private noncomputable def zhatToZMod (n : ℕ) (w : ZHat) : ZMod n :=
  ∑ r ∈ n.primeFactors.attach,
    let a : ℕ := n.factorization r.1
    let m : ℕ := n / r.1 ^ a
    let hcop : Nat.Coprime m (r.1 ^ a) :=
      Nat.Coprime.pow_right a
        (((Nat.mem_primeFactors.mp r.2).1.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_ordCompl (Nat.mem_primeFactors.mp r.2).1
            (Nat.mem_primeFactors.mp r.2).2.2)).symm)
    let inv_m : ℕ := (((ZMod.unitOfCoprime m hcop)⁻¹ : (ZMod (r.1 ^ a))ˣ) : ZMod (r.1 ^ a)).val
    let zr : ℕ := (PadicInt.toZModPow a (w ⟨r.1, (Nat.mem_primeFactors.mp r.2).1⟩)).val
    ((m : ZMod n) * (inv_m : ZMod n)) * (zr : ZMod n)

/-- Prime-power reduction law and CRT characterization of `zhatToZMod`. -/
private lemma zhatToZMod_cast_prime_pow {n r a : ℕ} (hn : n ≠ 0) (hr : r.Prime)
    (hd : r ^ a ∣ n) (w : ZHat) :
    ZMod.castHom hd (ZMod (r ^ a)) (zhatToZMod n w) =
      @PadicInt.toZModPow r ⟨hr⟩ a (w ⟨r, hr⟩) := by
  have : Fact r.Prime := ⟨hr⟩
  rcases Nat.eq_zero_or_pos a with rfl | hapos
  · have : Subsingleton (ZMod (r ^ 0)) := by change Subsingleton (ZMod 1); infer_instance
    exact Subsingleton.elim _ _
  have hr_mem : r ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr, dvd_trans (dvd_pow_self r hapos.ne') hd, hn⟩
  have hale : a ≤ n.factorization r :=
    (hr.pow_dvd_iff_le_factorization hn).mp hd
  simp only [zhatToZMod, map_sum, map_mul, map_natCast]
  rw [Finset.sum_eq_single ⟨r, hr_mem⟩]
  · set A := n.factorization r
    set m := n / r ^ A
    set hcop : Nat.Coprime m (r ^ A) :=
      Nat.Coprime.pow_right A
        ((hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hr hn)).symm)
    set inv_m : ℕ := (((ZMod.unitOfCoprime m hcop)⁻¹ : (ZMod (r ^ A))ˣ) : ZMod (r ^ A)).val
    have hmulA : (m : ZMod (r ^ A)) * (inv_m : ZMod (r ^ A)) = 1 := by
      simp only [inv_m, ZMod.natCast_val, ZMod.cast_id']
      exact Units.mul_inv (ZMod.unitOfCoprime m hcop)
    have hmul_a : (m : ZMod (r ^ a)) * (inv_m : ZMod (r ^ a)) = 1 := by
      have := congrArg (ZMod.castHom (pow_dvd_pow r hale) (ZMod (r ^ a))) hmulA
      simpa only [map_mul, map_natCast, map_one] using this
    rw [hmul_a, one_mul]
    have hcast : ZMod.cast (PadicInt.toZModPow A (w ⟨r, hr⟩)) =
        PadicInt.toZModPow a (w ⟨r, hr⟩) :=
      PadicInt.cast_toZModPow a A hale (w ⟨r, hr⟩)
    rw [← hcast, ZMod.cast_eq_val]
  · intro q _ hne
    have hqr : q.1 ≠ r := fun h => hne (Subtype.ext h)
    set Aq := n.factorization q.1
    have hq_pr : q.1.Prime := (Nat.mem_primeFactors.mp q.2).1
    have hcop_rq : Nat.Coprime (r ^ a) (q.1 ^ Aq) :=
      Nat.coprime_pow_primes a Aq hr hq_pr hqr.symm
    have hdvd_m : r ^ a ∣ n / q.1 ^ Aq := by
      have hmul : n = q.1 ^ Aq * (n / q.1 ^ Aq) :=
        (Nat.mul_div_cancel' (Nat.ordProj_dvd n q.1)).symm
      exact hcop_rq.dvd_of_dvd_mul_left (hmul ▸ hd)
    have hm0 : ((n / q.1 ^ Aq : ℕ) : ZMod (r ^ a)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_m
    rw [hm0, zero_mul, zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_attach _ ⟨r, hr_mem⟩))

/-- Two elements of `ZMod n` (`n ≠ 0`) agreeing modulo `r ^ (n.factorization r)` for every prime
factor `r` of `n` are equal. -/
private lemma zmod_eq_of_forall_primeFactors {n : ℕ} (hn : n ≠ 0) {x y : ZMod n}
    (h : ∀ r ∈ n.primeFactors,
      ZMod.castHom (Nat.ordProj_dvd n r) (ZMod (r ^ n.factorization r)) x =
        ZMod.castHom (Nat.ordProj_dvd n r) (ZMod (r ^ n.factorization r)) y) :
    x = y := by
  have : NeZero n := ⟨hn⟩
  have hdvd_sub : ∀ s : Finset ℕ, s ⊆ n.primeFactors →
      ((∏ r ∈ s, r ^ n.factorization r : ℕ) : ℤ) ∣ (x.val : ℤ) - (y.val : ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert r s hr ih =>
      intro hs
      have hrn : r ∈ n.primeFactors := hs (Finset.mem_insert_self r s)
      have hsn : s ⊆ n.primeFactors :=
        Finset.Subset.trans (Finset.subset_insert r s) hs
      rw [Finset.prod_insert hr, Nat.cast_mul]
      have hcop : Nat.Coprime (r ^ n.factorization r) (∏ q ∈ s, q ^ n.factorization q) :=
        Nat.Coprime.prod_right fun q hq =>
          Nat.coprime_pow_primes _ _ (Nat.mem_primeFactors.mp hrn).1
            (Nat.mem_primeFactors.mp (hsn hq)).1 (fun heq => hr (heq ▸ hq))
      have hd1 : ((r ^ n.factorization r : ℕ) : ℤ) ∣ (x.val : ℤ) - (y.val : ℤ) := by
        have hxy := h r hrn
        have hcast : ∀ z : ZMod n,
            ZMod.castHom (Nat.ordProj_dvd n r) (ZMod (r ^ n.factorization r)) z =
              (z.val : ZMod (r ^ n.factorization r)) := fun z => by
          rw [ZMod.castHom_apply, ZMod.cast_eq_val]
        rw [hcast x, hcast y] at hxy
        have hiz : ((x.val : ℤ) : ZMod (r ^ n.factorization r)) =
            ((y.val : ℤ) : ZMod (r ^ n.factorization r)) := by simpa using hxy
        exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hiz.symm
      exact IsCoprime.mul_dvd hcop.isCoprime hd1 (ih hsn)
  have hprod : (∏ r ∈ n.primeFactors, r ^ n.factorization r) = n :=
    Nat.prod_factorization_pow_eq_self hn
  have hdn : (n : ℤ) ∣ (x.val : ℤ) - (y.val : ℤ) := by
    have hd0 := hdvd_sub n.primeFactors (Finset.Subset.refl _)
    rwa [hprod] at hd0
  have hiz := (ZMod.intCast_eq_intCast_iff_dvd_sub (y.val : ℤ) (x.val : ℤ) n).mpr hdn
  simpa using hiz.symm

private lemma zhatToZMod_props :
    (∀ {n : ℕ}, n ≠ 0 → zhatToZMod n 0 = 0) ∧
    (∀ {n : ℕ}, n ≠ 0 → zhatToZMod n 1 = 1) ∧
    (∀ {n : ℕ}, n ≠ 0 → ∀ w₁ w₂ : ZHat,
      zhatToZMod n (w₁ + w₂) = zhatToZMod n w₁ + zhatToZMod n w₂) ∧
    (∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → ∀ (hd : m ∣ n) (w : ZHat),
      ZMod.castHom hd (ZMod m) (zhatToZMod n w) = zhatToZMod m w) ∧
    (∀ {n : ℕ}, n ≠ 0 → IsOpen {w : ZHat | zhatToZMod n w = 0}) ∧
    (∀ {n : ℕ}, n ≠ 0 → ∀ w : ZHat,
      zhatToZMod n w = 0 ↔ ∀ r : {r : ℕ // r.Prime},
        (r.1 : PadicInt r.1) ^ (n.factorization r.1) ∣ w r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    refine zmod_eq_of_forall_primeFactors hn fun r hr => ?_
    rw [zhatToZMod_cast_prime_pow hn (Nat.mem_primeFactors.mp hr).1 (Nat.ordProj_dvd n r)]
    simp
  · intro n hn
    refine zmod_eq_of_forall_primeFactors hn fun r hr => ?_
    have hrp := (Nat.mem_primeFactors.mp hr).1
    have : Fact r.Prime := ⟨hrp⟩
    rw [zhatToZMod_cast_prime_pow hn hrp (Nat.ordProj_dvd n r), map_one, Pi.one_apply, map_one]
  · intro n hn w₁ w₂
    refine zmod_eq_of_forall_primeFactors hn fun r hr => ?_
    have hrp := (Nat.mem_primeFactors.mp hr).1
    rw [map_add, zhatToZMod_cast_prime_pow hn hrp (Nat.ordProj_dvd n r),
      zhatToZMod_cast_prime_pow hn hrp (Nat.ordProj_dvd n r),
      zhatToZMod_cast_prime_pow hn hrp (Nat.ordProj_dvd n r), Pi.add_apply, map_add]
  · intro m n hm hn hd w
    refine zmod_eq_of_forall_primeFactors hm fun r hr => ?_
    have hrp := (Nat.mem_primeFactors.mp hr).1
    have hdm : r ^ m.factorization r ∣ m := Nat.ordProj_dvd m r
    have hdn : r ^ m.factorization r ∣ n := dvd_trans hdm hd
    have hcomp := ZMod.castHom_comp hdm hd
    have hc_app : ZMod.castHom hdm (ZMod (r ^ m.factorization r))
        (ZMod.castHom hd (ZMod m) (zhatToZMod n w)) =
        ZMod.castHom hdn (ZMod (r ^ m.factorization r)) (zhatToZMod n w) :=
      RingHom.congr_fun hcomp (zhatToZMod n w)
    rw [hc_app, zhatToZMod_cast_prime_pow hm hrp hdm, zhatToZMod_cast_prime_pow hn hrp hdn]
  · intro n hn
    refine isOpen_iff_mem_nhds.mpr fun w hw => ?_
    have hw0 : zhatToZMod n w = 0 := hw
    let U : Set ZHat :=
      ⋂ r ∈ n.primeFactors.attach,
        let rq : {p : ℕ // Nat.Prime p} := ⟨r.1, (Nat.mem_primeFactors.mp r.2).1⟩
        (fun v : ZHat => v rq) ⁻¹'
          ((PadicInt.toZModPow (p := rq.1) (n.factorization r.1)) ⁻¹' {0})
    have hUo : IsOpen U :=
      n.primeFactors.attach.finite_toSet.isOpen_biInter fun r _ =>
        let rq : {p : ℕ // Nat.Prime p} := ⟨r.1, (Nat.mem_primeFactors.mp r.2).1⟩
        (isOpen_padicInt_toZModPow_fiber rq.1 (n.factorization r.1) 0).preimage
          (continuous_apply rq)
    have hwU : w ∈ U := Set.mem_iInter₂.mpr fun ⟨r, hr⟩ _ => by
      change @PadicInt.toZModPow r ⟨(Nat.mem_primeFactors.mp hr).1⟩
        (n.factorization r) (w ⟨r, (Nat.mem_primeFactors.mp hr).1⟩) = 0
      rw [← zhatToZMod_cast_prime_pow hn (Nat.mem_primeFactors.mp hr).1
        (Nat.ordProj_dvd n r) w, hw0, map_zero]
    refine Filter.mem_of_superset (hUo.mem_nhds hwU) fun v hv => ?_
    refine zmod_eq_of_forall_primeFactors hn fun r hr => ?_
    have hvr : @PadicInt.toZModPow r ⟨(Nat.mem_primeFactors.mp hr).1⟩
        (n.factorization r) (v ⟨r, (Nat.mem_primeFactors.mp hr).1⟩) = 0 :=
      Set.mem_iInter₂.mp hv ⟨r, hr⟩ (Finset.mem_attach _ _)
    rw [zhatToZMod_cast_prime_pow hn (Nat.mem_primeFactors.mp hr).1
      (Nat.ordProj_dvd n r) v, map_zero, hvr]
  · intro n hn w
    refine ⟨fun h r => ?_, fun h => ?_⟩
    · have : Fact r.1.Prime := ⟨r.2⟩
      have h0 : @PadicInt.toZModPow r.1 ⟨r.2⟩ (n.factorization r.1) (w r) = 0 := by
        rw [← zhatToZMod_cast_prime_pow hn r.2 (Nat.ordProj_dvd n r.1) w, h, map_zero]
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
      exact h0
    · refine zmod_eq_of_forall_primeFactors hn fun r hr => ?_
      have hrp := (Nat.mem_primeFactors.mp hr).1
      have : Fact r.Prime := ⟨hrp⟩
      rw [zhatToZMod_cast_prime_pow hn hrp (Nat.ordProj_dvd n r) w, map_zero]
      have hd : (r : PadicInt r) ^ n.factorization r ∣ w ⟨r, hrp⟩ := h ⟨r, hrp⟩
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      exact hd

/-- Universal `ZHat`-exponentiation homomorphism into any Galois group `Ω ≃ₐ[K] Ω` (`IsGalois K Ω`)
generated by a single element `τ : Ω ≃ₐ[K] Ω`: continuous, mapping `ofAdd 1 ↦ τ`, injective whenever
every prime power `r ^ k` divides the order of `τ` on some finite Galois subextension, and
surjective whenever `τ` generates the Galois group of every finite Galois subextension. -/
private lemma exists_zhat_hom_of_element {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [IsGalois K Ω] (τ : Ω ≃ₐ[K] Ω) :
    ∃ Ψ : Multiplicative ZHat →* (Ω ≃ₐ[K] Ω),
      Continuous Ψ ∧
      Ψ (Multiplicative.ofAdd 1) = τ ∧
      (∀ (E : IntermediateField K Ω) [FiniteDimensional K E] [Normal K E] (w : ZHat),
        let τE := AlgEquiv.restrictNormalHom E τ
        AlgEquiv.restrictNormalHom E (Ψ (Multiplicative.ofAdd w)) =
          τE ^ (zhatToZMod (orderOf τE) w).val) ∧
      ((∀ (r : ℕ), r.Prime → ∀ k : ℕ, ∃ (E : IntermediateField K Ω),
          ∃ (_ : FiniteDimensional K E) (_ : Normal K E),
            r ^ k ∣ orderOf (AlgEquiv.restrictNormalHom E τ)) →
        Function.Injective Ψ) ∧
      ((∀ (E : IntermediateField K Ω) [FiniteDimensional K E] [Normal K E] (γ : E ≃ₐ[K] E),
          γ ∈ Subgroup.zpowers (AlgEquiv.restrictNormalHom E τ)) →
        Function.Surjective Ψ) := by
  classical
  rcases zhatToZMod_props with ⟨hz_zero, hz_one, hz_add, hz_dvd, hz_open, hz_zero_iff⟩
  have : Algebra.IsAlgebraic K Ω := Algebra.IsSeparable.isAlgebraic K Ω
  have : T2Space (Ω ≃ₐ[K] Ω) := gal_t2Space K Ω
  have hbasis := gal_nhds_one_open_normal_basis K Ω
  let sys : ZHat → ∀ (N : Subgroup (Ω ≃ₐ[K] Ω)) [N.Normal],
      IsOpen (N : Set (Ω ≃ₐ[K] Ω)) → (Ω ≃ₐ[K] Ω) ⧸ N := fun w N _ hO =>
    let _ : Finite ((Ω ≃ₐ[K] Ω) ⧸ N) := finite_quotient_of_isOpen N hO
    let y := QuotientGroup.mk' N τ
    y ^ (zhatToZMod (orderOf y) w).val
  have hord_pos : ∀ (N : Subgroup (Ω ≃ₐ[K] Ω)) [N.Normal], IsOpen (N : Set (Ω ≃ₐ[K] Ω)) →
      0 < orderOf (QuotientGroup.mk' N τ) := fun N _ hO => by
    have : Finite ((Ω ≃ₐ[K] Ω) ⧸ N) := finite_quotient_of_isOpen N hO
    exact (isOfFinOrder_of_finite (QuotientGroup.mk' N τ)).orderOf_pos
  have hpow_dvd : ∀ (N : Subgroup (Ω ≃ₐ[K] Ω)) [N.Normal]
      (y : (Ω ≃ₐ[K] Ω) ⧸ N) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
      (hord : orderOf y = m) (hd : m ∣ n) (w : ZHat),
      y ^ (zhatToZMod n w).val = y ^ (zhatToZMod m w).val := by
    intro N _ y m n hm hn hord hd w
    have : NeZero m := ⟨hm⟩
    have : NeZero n := ⟨hn⟩
    have hc := hz_dvd hm hn hd w
    rw [ZMod.castHom_apply, ZMod.cast_eq_val] at hc
    have hc' : ((zhatToZMod n w).val : ZMod m) = ((zhatToZMod m w).val : ZMod m) :=
      hc.trans (ZMod.natCast_zmod_val _).symm
    have hmod : (zhatToZMod n w).val % m = (zhatToZMod m w).val % m :=
      (ZMod.natCast_eq_natCast_iff _ _ m).mp hc'
    have hy1 : y ^ m = 1 := hord ▸ pow_orderOf_eq_one y
    rw [← Nat.div_add_mod (zhatToZMod n w).val m, ← Nat.div_add_mod (zhatToZMod m w).val m,
      pow_add, pow_add, pow_mul, pow_mul, hy1, one_pow, one_pow, one_mul, one_mul, hmod]
  have hcompat : ∀ (w : ZHat) (N₁ N₂ : Subgroup (Ω ≃ₐ[K] Ω)) [N₁.Normal]
      (hO₁ : IsOpen (N₁ : Set (Ω ≃ₐ[K] Ω))) [N₂.Normal]
      (hO₂ : IsOpen (N₂ : Set (Ω ≃ₐ[K] Ω))) (hle : N₁ ≤ N₂),
      QuotientGroup.map N₁ N₂ (MonoidHom.id _) (Subgroup.comap_id N₂ ▸ hle) (sys w N₁ hO₁) =
        sys w N₂ hO₂ := by
    intro w N₁ N₂ hN₁ hO₁ hN₂ hO₂ hle
    let f := QuotientGroup.map N₁ N₂ (MonoidHom.id _) (Subgroup.comap_id N₂ ▸ hle)
    set y₁ := QuotientGroup.mk' N₁ τ
    set y₂ := QuotientGroup.mk' N₂ τ
    have hfy : f y₁ = y₂ := rfl
    change f (y₁ ^ (zhatToZMod (orderOf y₁) w).val) = y₂ ^ (zhatToZMod (orderOf y₂) w).val
    rw [map_pow, hfy]
    have hd : orderOf y₂ ∣ orderOf y₁ := hfy ▸ orderOf_map_dvd f y₁
    have ho₁ : 0 < orderOf y₁ := by
      have : Finite ((Ω ≃ₐ[K] Ω) ⧸ N₁) := finite_quotient_of_isOpen N₁ hO₁
      exact (isOfFinOrder_of_finite y₁).orderOf_pos
    have ho₂ : 0 < orderOf y₂ := by
      have : Finite ((Ω ≃ₐ[K] Ω) ⧸ N₂) := finite_quotient_of_isOpen N₂ hO₂
      exact (isOfFinOrder_of_finite y₂).orderOf_pos
    exact hpow_dvd N₂ y₂ ho₂.ne' ho₁.ne' rfl hd w
  let liftObj : ∀ w : ZHat,
      {σ : Ω ≃ₐ[K] Ω //
        ∀ (N : Subgroup (Ω ≃ₐ[K] Ω)) [N.Normal] (hO : IsOpen (N : Set (Ω ≃ₐ[K] Ω))),
          QuotientGroup.mk' N σ = sys w N hO} :=
    fun w => Nonempty.some (nonempty_subtype.mpr
      (profinite_unique_lift_of_compatible hbasis (sys w) (hcompat w)).exists)
  let Ψ : Multiplicative ZHat →* (Ω ≃ₐ[K] Ω) :=
    { toFun := fun x => (liftObj (Multiplicative.toAdd x)).1
      map_one' :=
        (profinite_unique_lift_of_compatible hbasis (sys 0) (hcompat 0)).unique
          (liftObj 0).2 fun N _ hO => by
            dsimp only [sys]
            rw [hz_zero (hord_pos N hO).ne', ZMod.val_zero, pow_zero, map_one]
      map_mul' := fun x₁ x₂ =>
        (profinite_unique_lift_of_compatible hbasis
          (sys (Multiplicative.toAdd x₁ + Multiplicative.toAdd x₂))
          (hcompat _)).unique (liftObj _).2 fun N _ hO => by
            rw [map_mul, (liftObj (Multiplicative.toAdd x₁)).2 N hO,
              (liftObj (Multiplicative.toAdd x₂)).2 N hO]
            dsimp only [sys]
            set y := QuotientGroup.mk' N τ
            set m := orderOf y
            have hm : m ≠ 0 := (hord_pos N hO).ne'
            have : NeZero m := ⟨hm⟩
            set s12 : ℕ := (zhatToZMod m (Multiplicative.toAdd x₁)).val +
              (zhatToZMod m (Multiplicative.toAdd x₂)).val
            rw [hz_add hm, ← pow_add, ZMod.val_add]
            change y ^ s12 = y ^ (s12 % m)
            have hdiv : s12 = m * (s12 / m) + s12 % m := (Nat.div_add_mod s12 m).symm
            have hym : y ^ m = 1 := pow_orderOf_eq_one y
            conv_lhs => rw [hdiv, pow_add, pow_mul, hym, one_pow, one_mul] }
  have hΨ_cont : Continuous Ψ := by
    refine continuous_of_continuousAt_one Ψ (Filter.tendsto_def.mpr fun U hU => ?_)
    rw [map_one] at hU
    rcases hbasis U hU with ⟨N, hN, hO, hNU⟩
    have : N.Normal := hN
    have hm : orderOf (QuotientGroup.mk' N τ) ≠ 0 := (hord_pos N hO).ne'
    let V : Set (Multiplicative ZHat) :=
      Multiplicative.toAdd ⁻¹' {w : ZHat | zhatToZMod (orderOf (QuotientGroup.mk' N τ)) w = 0}
    have hVo : IsOpen V := (hz_open hm).preimage continuous_toAdd
    refine Filter.mem_of_superset (hVo.mem_nhds (hz_zero hm)) fun x hx => hNU ?_
    have h0 : zhatToZMod (orderOf (QuotientGroup.mk' N τ)) (Multiplicative.toAdd x) = 0 := hx
    have hmk : QuotientGroup.mk' N (Ψ x) = 1 := by
      change QuotientGroup.mk' N (liftObj (Multiplicative.toAdd x)).1 = 1
      rw [(liftObj (Multiplicative.toAdd x)).2 N hO]
      dsimp only [sys]
      rw [h0, ZMod.val_zero, pow_zero]
    exact (QuotientGroup.eq_one_iff (Ψ x)).mp hmk
  have hΨ_one : Ψ (Multiplicative.ofAdd 1) = τ :=
    (profinite_unique_lift_of_compatible hbasis (sys 1) (hcompat 1)).unique
      (liftObj 1).2 fun N _ hO => by
        dsimp only [sys]
        set y := QuotientGroup.mk' N τ
        have hpos : 0 < orderOf y := hord_pos N hO
        by_cases h1 : orderOf y = 1
        · have hy1 : y = 1 := orderOf_eq_one_iff.mp h1
          simp [hy1]
        · have : Fact (1 < orderOf y) := ⟨by omega⟩
          rw [hz_one hpos.ne', ZMod.val_one, pow_one]
  have hΨ_res : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E] [Normal K E] (w : ZHat),
      AlgEquiv.restrictNormalHom E (Ψ (Multiplicative.ofAdd w)) =
        (AlgEquiv.restrictNormalHom E τ) ^
          (zhatToZMod (orderOf (AlgEquiv.restrictNormalHom E τ)) w).val := by
    intro E _ _ w
    let resE := AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) E
    let N : Subgroup (Ω ≃ₐ[K] Ω) := resE.ker
    have : N.Normal := resE.normal_ker
    have hN_eq : N = E.fixingSubgroup := E.restrictNormalHom_ker
    have hO : IsOpen (N : Set (Ω ≃ₐ[K] Ω)) := hN_eq ▸ E.fixingSubgroup_isOpen
    let qbar : (Ω ≃ₐ[K] Ω) ⧸ N →* (E ≃ₐ[K] E) := QuotientGroup.kerLift resE
    have hq_inj : Function.Injective qbar := QuotientGroup.kerLift_injective resE
    have hord_eq : orderOf (QuotientGroup.mk' N τ) = orderOf (resE τ) :=
      (orderOf_injective qbar hq_inj (QuotientGroup.mk' N τ)).symm
    have hmk : QuotientGroup.mk' N (Ψ (Multiplicative.ofAdd w)) = sys w N hO :=
      (liftObj w).2 N hO
    have hq := congrArg qbar hmk
    dsimp only [sys] at hq
    rw [map_pow] at hq
    change resE (Ψ (Multiplicative.ofAdd w)) =
      (resE τ) ^ (zhatToZMod (orderOf (QuotientGroup.mk' N τ)) w).val at hq
    rwa [hord_eq] at hq
  refine ⟨Ψ, hΨ_cont, hΨ_one, hΨ_res, fun hdiv => ?_, fun hgen => ?_⟩
  · intro x₁ x₂ heq
    have h1 : Ψ (x₁ * x₂⁻¹) = 1 := by rw [map_mul, map_inv, heq, mul_inv_cancel]
    set w : ZHat := Multiplicative.toAdd (x₁ * x₂⁻¹)
    have hw0 : w = 0 := by
      funext r
      have hmod_all : ∀ k : ℕ, PadicInt.toZModPow k (w r) = 0 := by
        intro k
        rcases hdiv r.1 r.2 k with ⟨E, hEfin, hEnorm, hdk⟩
        have : FiniteDimensional K E := hEfin
        have : Normal K E := hEnorm
        set τE := AlgEquiv.restrictNormalHom E τ
        have hpos : 0 < orderOf τE := (isOfFinOrder_of_finite τE).orderOf_pos
        have : NeZero (orderOf τE) := ⟨hpos.ne'⟩
        have hpow1 : τE ^ (zhatToZMod (orderOf τE) w).val = 1 := by
          have hr := hΨ_res E w
          simp only [w, ofAdd_toAdd, h1, map_one] at hr
          exact hr.symm
        have hdvd_val : orderOf τE ∣ (zhatToZMod (orderOf τE) w).val :=
          orderOf_dvd_of_pow_eq_one hpow1
        have hval0 : (zhatToZMod (orderOf τE) w).val = 0 :=
          Nat.eq_zero_of_dvd_of_lt hdvd_val (ZMod.val_lt _)
        have hz0 : zhatToZMod (orderOf τE) w = 0 := ZMod.val_injective _ (by simpa using hval0)
        have hd_padic : (r.1 : PadicInt r.1) ^ ((orderOf τE).factorization r.1) ∣ w r :=
          (hz_zero_iff hpos.ne' w).mp hz0 r
        have hkle : k ≤ (orderOf τE).factorization r.1 :=
          (r.2.pow_dvd_iff_le_factorization hpos.ne').mp hdk
        have hdk_padic : (r.1 : PadicInt r.1) ^ k ∣ w r :=
          dvd_trans (pow_dvd_pow _ hkle) hd_padic
        rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
        exact hdk_padic
      by_contra hnz
      have hpos : 0 < ‖w r‖ := norm_pos_iff.mpr hnz
      have hr1 : (1 : ℝ) < (r.1 : ℝ) := by exact_mod_cast r.2.one_lt
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
        (inv_nonneg.mpr (by positivity)) (inv_lt_one_of_one_lt₀ hr1)
      rcases (Metric.tendsto_atTop.mp ht) ‖w r‖ hpos with ⟨M, hM⟩
      have hmem : w r ∈ Ideal.span {(r.1 : PadicInt r.1) ^ M} := by
        rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, hmod_all M]
      have hle := (PadicInt.norm_le_pow_iff_mem_span_pow (w r) M).mpr hmem
      have hlt := hM M (le_refl M)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (by positivity)) M)]
        at hlt
      rw [zpow_neg, zpow_natCast, ← inv_pow] at hle
      linarith
    exact mul_inv_eq_one.mp (Multiplicative.toAdd.injective hw0)
  · intro σ
    have : CompactSpace (Multiplicative ZHat) := inferInstanceAs (CompactSpace ZHat)
    have hrng_closed : IsClosed (Set.range Ψ) := (isCompact_range hΨ_cont).isClosed
    by_contra hnot
    have hop : IsOpen (Set.range Ψ)ᶜ := hrng_closed.isOpen_compl
    have h1_mem : (1 : Ω ≃ₐ[K] Ω) ∈ (fun g => g * σ) ⁻¹' (Set.range Ψ)ᶜ := by
      simpa using hnot
    have h1_nhds : (fun g => g * σ) ⁻¹' (Set.range Ψ)ᶜ ∈ nhds (1 : Ω ≃ₐ[K] Ω) :=
      (hop.preimage (continuous_id.mul continuous_const)).mem_nhds h1_mem
    rw [krullTopology_mem_nhds_one_iff_of_normal] at h1_nhds
    rcases h1_nhds with ⟨E, hEfin, hEnorm, hsub⟩
    have : FiniteDimensional K E := hEfin
    have : Normal K E := hEnorm
    rcases hgen E (AlgEquiv.restrictNormalHom E σ) with ⟨m, hm⟩
    let w : ZHat := fun _ => (m : PadicInt _)
    have hres_eq : AlgEquiv.restrictNormalHom E (Ψ (Multiplicative.ofAdd w)) =
        AlgEquiv.restrictNormalHom E σ := by
      have hwm : Ψ (Multiplicative.ofAdd w) = τ ^ m := by
        have : w = m • (1 : ZHat) := by funext _; simp [w]
        rw [this, ofAdd_zsmul, map_zpow, hΨ_one]
      rw [hwm, map_zpow]
      exact hm
    have hker : Ψ (Multiplicative.ofAdd w) * σ⁻¹ ∈ E.fixingSubgroup := by
      rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv, hres_eq, mul_inv_cancel]
    have hnotin : (Ψ (Multiplicative.ofAdd w) * σ⁻¹) * σ ∉ Set.range Ψ := hsub hker
    rw [inv_mul_cancel_right] at hnotin
    exact hnotin ⟨Multiplicative.ofAdd w, rfl⟩

/-- Every prime finite field `ZMod q` is quasi-finite: its absolute Galois group is topologically
isomorphic to `Multiplicative ZHat`. -/
theorem finiteField_isQuasiFiniteField (q : ℕ) [hq : Fact q.Prime] :
    IsQuasiFiniteField (ZMod q) := by
  classical
  set Fq := ZMod q
  have : IsAlgClosure Fq (AlgebraicClosure Fq) :=
    { isAlgClosed := inferInstance, isAlgebraic := inferInstance }
  have hΩq_gal : IsGalois Fq (AlgebraicClosure Fq) :=
    isGalois_of_perfect_closure Fq (AlgebraicClosure Fq)
  set Ω := AlgebraicClosure Fq
  have : IsGalois Fq Ω := hΩq_gal
  -- Arithmetic Frobenius `frob : Ω ≃ₐ[Fq] Ω`, `x ↦ x ^ q`.
  have hfrob_bij : Function.Bijective (frobenius Ω q) := bijective_frobenius Ω q
  let frobRing : Ω ≃+* Ω := RingEquiv.ofBijective (frobenius Ω q) hfrob_bij
  let frob : Ω ≃ₐ[Fq] Ω :=
    { frobRing with
      commutes' := fun c => by
        change (algebraMap Fq Ω c) ^ q = algebraMap Fq Ω c
        rw [← map_pow, ZMod.pow_card] }
  have hfrob_apply : ∀ x : Ω, frob x = x ^ q := fun _ => rfl
  have hfrob_pow : ∀ (m : ℕ) (x : Ω), (frob ^ m) x = x ^ (q ^ m) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [pow_succ', AlgEquiv.mul_apply, ih, hfrob_apply, ← pow_mul, ← pow_succ]
  -- Order of `frob` restricted to any finite Galois `E / Fq` equals `Module.finrank Fq E`.
  have hord_frob : ∀ (E : IntermediateField Fq Ω) [FiniteDimensional Fq E] [Normal Fq E],
      orderOf (AlgEquiv.restrictNormalHom E frob) = Module.finrank Fq E := by
    intro E _ _
    set d := Module.finrank Fq E
    have hd_pos : 0 < d := Module.finrank_pos
    have : Finite E := Module.finite_of_finite Fq
    let _ : Fintype E := Fintype.ofFinite E
    have hcardE : Fintype.card E = q ^ d := by
      have hc := Module.card_eq_pow_finrank (K := Fq) (V := E)
      have hcardFq : Fintype.card Fq = q := ZMod.card q
      rwa [hcardFq] at hc
    set fE := AlgEquiv.restrictNormalHom E frob
    have hfE_pow : ∀ (m : ℕ) (y : E), (fE ^ m) y = y ^ (q ^ m) := fun m y => by
      apply Subtype.ext
      have h1 : ∀ k : ℕ, ((fE ^ k) y).1 = ((frob ^ k) y.1) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply]
          exact (AlgEquiv.restrictNormal_commutes frob E _).trans (congrArg frob ihk)
      rw [h1 m, hfrob_pow]
      rfl
    have hfE_d : fE ^ d = 1 := by
      ext y
      have h1 := hfE_pow d y
      rw [← hcardE, FiniteField.pow_card] at h1
      exact congrArg Subtype.val h1
    have hdvd : orderOf fE ∣ d := orderOf_dvd_of_pow_eq_one hfE_d
    have hpos_o : 0 < orderOf fE := Nat.pos_of_dvd_of_pos hdvd hd_pos
    have hle_o : orderOf fE ≤ d := Nat.le_of_dvd hd_pos hdvd
    by_contra hne
    have hlt_o : orderOf fE < d := lt_of_le_of_ne hle_o hne
    set m := orderOf fE
    let P : Polynomial E := Polynomial.X ^ (q ^ m) - Polynomial.X
    have hP_deg : P.natDegree = q ^ m := by
      refine (Polynomial.natDegree_sub_eq_left_of_natDegree_lt ?_).trans
        (Polynomial.natDegree_X_pow (q ^ m))
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
      exact one_lt_pow₀ hq.out.one_lt hpos_o.ne'
    have hP_ne0 : P ≠ 0 := fun h => by
      rw [h, Polynomial.natDegree_zero] at hP_deg
      exact (pow_pos hq.out.pos m).ne' hP_deg.symm
    have hall_root : (Finset.univ : Finset E) ⊆ P.roots.toFinset := fun y _ => by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      have hy : y ^ (q ^ m) = y := by
        rw [← hfE_pow m y, pow_orderOf_eq_one, AlgEquiv.one_apply]
      exact sub_eq_zero.mpr hy
    have hcard_le : q ^ d ≤ q ^ m := calc
      q ^ d = (Finset.univ : Finset E).card := hcardE.symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hall_root
      _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = q ^ m := hP_deg
    exact not_lt_of_ge hcard_le (Nat.pow_lt_pow_right hq.out.one_lt hlt_o)
  rcases exists_zhat_hom_of_element frob with ⟨Ψ, hΨ_cont, _, _, hΨ_inj_of, hΨ_surj_of⟩
  have hΨ_inj : Function.Injective Ψ := hΨ_inj_of fun r hr k => by
    let n : ℕ := max 1 (r ^ k)
    have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_max_left 1 (r ^ k))
    -- Construct the degree-`n` finite field `E = {x : Ω | x ^ (q ^ n) = x}` inside `Ω`!
    let P : Polynomial Ω := Polynomial.X ^ (q ^ n) - Polynomial.X
    have hqm_gt1 : 1 < q ^ n := one_lt_pow₀ hq.out.one_lt hn_pos.ne'
    have hP_deg : P.natDegree = q ^ n := by
      refine (Polynomial.natDegree_sub_eq_left_of_natDegree_lt ?_).trans
        (Polynomial.natDegree_X_pow (q ^ n))
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
      exact hqm_gt1
    have hP_ne0 : P ≠ 0 := fun h => by
      rw [h, Polynomial.natDegree_zero] at hP_deg
      exact (pow_pos hq.out.pos n).ne' hP_deg.symm
    have hP_deriv : P.derivative = -1 := by
      simp only [P, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_X]
      have hq0 : ((q ^ n : ℕ) : Ω) = 0 := by
        rw [Nat.cast_pow, CharP.cast_eq_zero Ω q, zero_pow hn_pos.ne']
      simp [hq0]
    have hP_sep : P.Separable :=
      ⟨0, -1, by rw [hP_deriv]; ring⟩
    let E : IntermediateField Fq Ω :=
      { carrier := {x : Ω | x ^ (q ^ n) = x}
        algebraMap_mem' := fun c => by
          have := hfrob_pow n (algebraMap Fq Ω c)
          have hfix : ∀ m : ℕ, (frob ^ m) (algebraMap Fq Ω c) = algebraMap Fq Ω c :=
            fun m => (frob ^ m).commutes c
          exact this.symm.trans (hfix n)
        zero_mem' := zero_pow (pow_ne_zero n hq.out.ne_zero)
        one_mem' := one_pow _
        add_mem' := fun {a b} ha hb => by
          change (a + b) ^ (q ^ n) = a + b
          rw [add_pow_char_pow, ha, hb]
        mul_mem' := fun {a b} ha hb => by
          change (a * b) ^ (q ^ n) = a * b
          rw [mul_pow, ha, hb]
        inv_mem' := fun {a} ha => by
          change a⁻¹ ^ (q ^ n) = a⁻¹
          rw [inv_pow, ha] }
    have hE_eq_roots : (E : Set Ω) = (P.roots.toFinset : Set Ω) := by
      ext x
      simp only [SetLike.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def, P, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      rfl
    have hP_nodup : P.roots.Nodup := Polynomial.nodup_roots hP_sep
    have hP_splits : P.Splits := IsAlgClosed.splits P
    have hcard_roots : P.roots.toFinset.card = q ^ n := by
      rw [Multiset.toFinset_card_of_nodup hP_nodup, hP_splits.natDegree_eq_card_roots.symm, hP_deg]
    have hE_fintype : Finite ↥E :=
      Set.finite_coe_iff.mpr (hE_eq_roots ▸ P.roots.toFinset.finite_toSet)
    let _ : Fintype ↥E := Fintype.ofFinite ↥E
    have hcardE : Fintype.card ↥E = q ^ n := by
      have h1 : Fintype.card ↥E = Fintype.card ↥(P.roots.toFinset : Set Ω) :=
        Fintype.card_congr
          ⟨fun x => ⟨x.1, hE_eq_roots.subset x.2⟩,
           fun x => ⟨x.1, hE_eq_roots.symm.subset x.2⟩, fun _ => rfl, fun _ => rfl⟩
      have h2 : Fintype.card ↥(P.roots.toFinset : Set Ω) = P.roots.toFinset.card :=
        Fintype.card_coe P.roots.toFinset
      rw [h1, h2, hcard_roots]
    have hE_fin : FiniteDimensional Fq ↥E := Module.Finite.of_finite
    have hE_fr : Module.finrank Fq ↥E = n := by
      have hc := Module.card_eq_pow_finrank (K := Fq) (V := ↥E)
      have hcardFq : Fintype.card Fq = q := ZMod.card q
      rw [hcardFq, hcardE] at hc
      exact Nat.pow_right_injective hq.out.one_lt hc.symm
    have hE_norm : Normal Fq ↥E :=
      ((InfiniteGalois.normal_iff_isGalois E).mp ⟨fun σ hσ ρ => by
        rw [IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
        intro x hx
        have hρx : ρ.symm x ∈ E := by
          change (ρ.symm x) ^ (q ^ n) = ρ.symm x
          rw [← map_pow, show x ^ (q ^ n) = x from hx]
        change ρ (σ (ρ.symm x)) = x
        rw [hσ (ρ.symm x) hρx, ρ.apply_symm_apply]⟩).to_normal
    refine ⟨E, hE_fin, hE_norm, ?_⟩
    rw [hord_frob E, hE_fr]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · have hmax : n = r ^ k := max_eq_right (one_le_pow₀ hr.one_lt.le)
      rw [hmax]
  have hΨ_surj : Function.Surjective Ψ := hΨ_surj_of fun E _ _ γ => by
    have hE_gal : IsGalois Fq E :=
      { to_isSeparable := inferInstance, to_normal := inferInstance }
    have hcard_aut : Fintype.card (E ≃ₐ[Fq] E) = Module.finrank Fq E :=
      (Nat.card_eq_fintype_card (α := E ≃ₐ[Fq] E)).symm.trans
        (IsGalois.card_aut_eq_finrank Fq E)
    have hcard_zp : Fintype.card ↥(Subgroup.zpowers (AlgEquiv.restrictNormalHom E frob)) =
        Fintype.card (E ≃ₐ[Fq] E) := by
      rw [Fintype.card_zpowers, hord_frob E, hcard_aut]
    have htop : Subgroup.zpowers (AlgEquiv.restrictNormalHom E frob) = ⊤ :=
      Subgroup.eq_top_of_card_eq _
        (by simpa only [Nat.card_eq_fintype_card] using hcard_zp)
    exact htop.symm ▸ Subgroup.mem_top γ
  have : CompactSpace (Multiplicative ZHat) := inferInstanceAs (CompactSpace ZHat)
  have : Algebra.IsAlgebraic Fq Ω := IsAlgClosure.isAlgebraic
  have : T2Space (Ω ≃ₐ[Fq] Ω) := gal_t2Space Fq Ω
  let eZ : Multiplicative ZHat ≃ₜ* (Ω ≃ₐ[Fq] Ω) :=
    continuousMulEquivOfBijective Ψ ⟨hΨ_inj, hΨ_surj⟩ hΨ_cont
  exact ⟨(absGaloisGroupEquiv Fq Ω).trans eZ.symm⟩

/-- Universal positive answer inside `AlgebraicClosure (ZMod q)`: for every prime `q`, every
algebraic extension `L` of `ZMod q` is perfect and contains an algebraic quasi-finite subfield
(namely its prime subfield, isomorphic to `ZMod q`). -/
theorem finiteFieldClosure_universal_quasiFinite_descent (q : ℕ) [Fact q.Prime]
    (L : IntermediateField (ZMod q) (AlgebraicClosure (ZMod q))) :
    PerfectField ↥L ∧ AdmitsAlgebraicQuasiFiniteSubfield ↥L := by
  have : CharP ↥L q := charP_of_injective_algebraMap (algebraMap (ZMod q) ↥L).injective q
  have hperf : PerfectField ↥L := by
    have : PerfectRing ↥L q := PerfectRing.ofSurjective ↥L q fun x => by
      rcases surjective_frobenius (AlgebraicClosure (ZMod q)) q x.1 with ⟨y, hy⟩
      -- In an algebraic extension of `ZMod q`, every `y` with `y^q ∈ L` satisfies `y ∈ L` because
      -- `ZMod q(x)` is a finite (hence perfect) field containing `x`!
      let F : IntermediateField (ZMod q) (AlgebraicClosure (ZMod q)) :=
        IntermediateField.adjoin (ZMod q) ({x.1} : Set (AlgebraicClosure (ZMod q)))
      have : FiniteDimensional (ZMod q) ↥F :=
        IntermediateField.adjoin.finiteDimensional
          ((Algebra.IsAlgebraic.isAlgebraic (R := ZMod q) x.1).isIntegral)
      have : Finite ↥F := Module.finite_of_finite (ZMod q)
      have : CharP ↥F q := charP_of_injective_algebraMap (algebraMap (ZMod q) ↥F).injective q
      rcases surjective_frobenius ↥F q ⟨x.1, IntermediateField.mem_adjoin_simple_self _ x.1⟩
        with ⟨z, hz⟩
      have hzy : z.1 = y := by
        have hpow : (z.1 - y) ^ q = 0 := by
          rw [sub_pow_char]
          have hz' : z.1 ^ q = x.1 := congrArg Subtype.val hz
          have hy' : y ^ q = x.1 := hy
          rw [hz', hy', sub_self]
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)
      have hF_le : F ≤ L := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ rfl
        exact x.2
      exact ⟨⟨z.1, hF_le z.2⟩, Subtype.ext (show z.1 ^ q = x.1 from congrArg Subtype.val hz)⟩
    exact PerfectRing.toPerfectField ↥L q
  let K : Subfield ↥L := (algebraMap (ZMod q) ↥L).fieldRange
  let eK : ZMod q ≃+* ↥K :=
    RingEquiv.ofBijective (algebraMap (ZMod q) ↥L).rangeRestrict
      ⟨fun a b h => (algebraMap (ZMod q) ↥L).injective (congrArg Subtype.val h),
        (algebraMap (ZMod q) ↥L).rangeRestrict_surjective⟩
  have halg_K : Algebra.IsAlgebraic ↥K ↥L := by
    have : Algebra.IsAlgebraic (ZMod q) ↥L :=
      Algebra.IsAlgebraic.tower_bot (K := ZMod q) (L := ↥L) (A := AlgebraicClosure (ZMod q))
    refine ⟨fun x => ?_⟩
    rcases Algebra.IsAlgebraic.isAlgebraic (R := ZMod q) x with ⟨P, hP0, hPx⟩
    refine ⟨P.map eK.toRingHom, Polynomial.map_ne_zero hP0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap ↥K ↥L).comp eK.toRingHom = algebraMap (ZMod q) ↥L :=
      RingHom.ext fun _ => rfl
    rw [hcomp, ← Polynomial.aeval_def]
    exact hPx
  -- Transfer `IsQuasiFiniteField (ZMod q)` along `eK : ZMod q ≃+* ↥K`.
  rcases finiteField_isQuasiFiniteField q with ⟨φq⟩
  have : IsAlgClosure (ZMod q) (AlgebraicClosure (ZMod q)) :=
    { isAlgClosed := inferInstance, isAlgebraic := inferInstance }
  have : IsAlgClosure ↥K (AlgebraicClosure ↥K) :=
    { isAlgClosed := inferInstance, isAlgebraic := inferInstance }
  have : Finite ↥K := Finite.of_equiv (ZMod q) eK.toEquiv
  have : PerfectField ↥K := inferInstance
  have : IsGalois ↥K (AlgebraicClosure ↥K) :=
    isGalois_of_perfect_closure ↥K (AlgebraicClosure ↥K)
  let eΩ : AlgebraicClosure (ZMod q) ≃+* AlgebraicClosure ↥K :=
    IsAlgClosure.equivOfEquiv (AlgebraicClosure (ZMod q)) (AlgebraicClosure ↥K) eK
  have heΩ_alg : ∀ c : ZMod q,
      eΩ (algebraMap (ZMod q) (AlgebraicClosure (ZMod q)) c) =
        algebraMap ↥K (AlgebraicClosure ↥K) (eK c) :=
    IsAlgClosure.equivOfEquiv_algebraMap _ _ eK
  have heΩ_symm : ∀ c : ↥K,
      eΩ.symm (algebraMap ↥K (AlgebraicClosure ↥K) c) =
        algebraMap (ZMod q) (AlgebraicClosure (ZMod q)) (eK.symm c) :=
    IsAlgClosure.equivOfEquiv_symm_algebraMap _ _ eK
  let fwd : (AlgebraicClosure ↥K ≃ₐ[↥K] AlgebraicClosure ↥K) →*
      (AlgebraicClosure (ZMod q) ≃ₐ[ZMod q] AlgebraicClosure (ZMod q)) :=
    { toFun := fun σ =>
        { (eΩ.trans (σ.toRingEquiv.trans eΩ.symm)) with
          commutes' := fun c => by
            change eΩ.symm (σ (eΩ (algebraMap (ZMod q) _ c))) = algebraMap (ZMod q) _ c
            rw [heΩ_alg, σ.commutes, heΩ_symm, eK.symm_apply_apply] }
      map_one' := AlgEquiv.ext fun z => eΩ.symm_apply_apply z
      map_mul' := fun σ τ => AlgEquiv.ext fun z => by
        change eΩ.symm (σ (τ (eΩ z))) = eΩ.symm (σ (eΩ (eΩ.symm (τ (eΩ z)))))
        rw [eΩ.apply_symm_apply] }
  have hbij : Function.Bijective fwd :=
    ⟨fun σ τ h => AlgEquiv.ext fun w => eΩ.symm.injective (by
        have hw := AlgEquiv.congr_fun h (eΩ.symm w)
        change eΩ.symm (σ (eΩ (eΩ.symm w))) = eΩ.symm (τ (eΩ (eΩ.symm w))) at hw
        rwa [eΩ.apply_symm_apply] at hw),
      fun ρ =>
        ⟨{ (eΩ.symm.trans (ρ.toRingEquiv.trans eΩ)) with
            commutes' := fun c => by
              change eΩ (ρ (eΩ.symm (algebraMap ↥K _ c))) = algebraMap ↥K _ c
              rw [heΩ_symm, ρ.commutes, heΩ_alg, eK.apply_symm_apply] },
          AlgEquiv.ext fun z => by
            change eΩ.symm (eΩ (ρ (eΩ.symm (eΩ z)))) = ρ z
            rw [eΩ.symm_apply_apply, eΩ.symm_apply_apply]⟩⟩
  have hcont : Continuous fwd :=
    continuous_of_continuousAt_one fwd (Filter.tendsto_def.mpr fun U hU => by
      classical
      rw [map_one, krullTopology_mem_nhds_one_iff] at hU
      rcases hU with ⟨E, hEfin, hEU⟩
      have : FiniteDimensional (ZMod q) ↥E := hEfin
      have hE_finite : Finite ↥E := Module.finite_of_finite (ZMod q)
      have hS_fin : (eΩ '' (E : Set (AlgebraicClosure (ZMod q)))).Finite :=
        (Set.finite_coe_iff.mp hE_finite).image eΩ
      let EK : IntermediateField ↥K (AlgebraicClosure ↥K) :=
        IntermediateField.adjoin ↥K (hS_fin.toFinset : Set (AlgebraicClosure ↥K))
      have : FiniteDimensional ↥K ↥EK :=
        IntermediateField.finiteDimensional_adjoin fun w _ =>
          (Algebra.IsAlgebraic.isAlgebraic (R := ↥K) w).isIntegral
      refine Filter.mem_of_superset (EK.fixingSubgroup_isOpen.mem_nhds EK.fixingSubgroup.one_mem)
        fun σ hσ => hEU ?_
      rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
      intro y hy
      change eΩ.symm (σ (eΩ y)) = y
      have hmem : eΩ y ∈ EK := IntermediateField.subset_adjoin ↥K _
        (hS_fin.mem_toFinset.mpr ⟨y, hy, rfl⟩)
      rw [hσ (eΩ y) hmem, eΩ.symm_apply_apply])
  have : T2Space (AlgebraicClosure (ZMod q) ≃ₐ[ZMod q] AlgebraicClosure (ZMod q)) :=
    gal_t2Space (ZMod q) (AlgebraicClosure (ZMod q))
  let eGalK : (AlgebraicClosure ↥K ≃ₐ[↥K] AlgebraicClosure ↥K) ≃ₜ*
      (AlgebraicClosure (ZMod q) ≃ₐ[ZMod q] AlgebraicClosure (ZMod q)) :=
    continuousMulEquivOfBijective fwd hbij hcont
  have hK_qf : IsQuasiFiniteField ↥K :=
    ⟨(((absGaloisGroupEquiv ↥K (AlgebraicClosure ↥K)).trans eGalK).trans
      (absGaloisGroupEquiv (ZMod q) (AlgebraicClosure (ZMod q))).symm).trans φq⟩
  exact ⟨hperf, K, halg_K, hK_qf⟩

/-- General positive-side realization from any continuous injective `ZHat`-embedding into
`Gal(Ω / F₀)` (`F₀` a field, `Ω = AlgebraicClosure F₀`, `IsGalois F₀ Ω`): for every prime `p`,
produces an intermediate field `L : IntermediateField F₀ Ω` with `HasZpAbsoluteGaloisGroup p ↥L`,
`AdmitsAlgebraicQuasiFiniteSubfield ↥L`, and full maximal procyclic descent spectrum
`{S : Set ℕ | (∀ r ∈ S, r.Prime) ∧ p ∈ S}`. -/
private lemma exists_zp_field_of_zhat_embedding (F₀ : Type) [Field F₀] [PerfectField F₀]
    (p : ℕ) [hp : Fact p.Prime]
    (Ψ : Multiplicative ZHat →* (AlgebraicClosure F₀ ≃ₐ[F₀] AlgebraicClosure F₀))
    (hΨ_cont : Continuous Ψ) (hΨ_inj : Function.Injective Ψ) :
    ∃ L : IntermediateField F₀ (AlgebraicClosure F₀),
      PerfectField ↥L ∧
      HasZpAbsoluteGaloisGroup p ↥L ∧
      AdmitsAlgebraicQuasiFiniteSubfield ↥L ∧
      ProcyclicDescentSpectrum ↥L = {S : Set ℕ | (∀ r ∈ S, r.Prime) ∧ p ∈ S} := by
  classical
  have : IsAlgClosure F₀ (AlgebraicClosure F₀) :=
    { isAlgClosed := inferInstance, isAlgebraic := inferInstance }
  have hF₀_gal : IsGalois F₀ (AlgebraicClosure F₀) :=
    isGalois_of_perfect_closure F₀ (AlgebraicClosure F₀)
  set Ω := AlgebraicClosure F₀
  have : IsGalois F₀ Ω := hF₀_gal
  have : CompactSpace (Multiplicative ZHat) := inferInstanceAs (CompactSpace ZHat)
  have : CompactSpace (Multiplicative (PadicInt p)) := inferInstanceAs (CompactSpace (PadicInt p))
  have : T2Space (Ω ≃ₐ[F₀] Ω) := gal_t2Space F₀ Ω
  -- Embed `Multiplicative ℤ_[p]` into `Multiplicative ZHat` as the `p`-th coordinate slice.
  let ιp : Multiplicative (PadicInt p) →* Multiplicative ZHat :=
    { toFun := fun x => Multiplicative.ofAdd fun q =>
        if h : q.1 = p then padicCast h.symm (Multiplicative.toAdd x) else 0
      map_one' := by
        apply Multiplicative.toAdd.injective
        funext q
        by_cases hq : q.1 = p
        · have hqp : q = ⟨p, hp.out⟩ := Subtype.ext hq
          subst hqp; simp [padicCast_rfl]
        · simp [hq]
      map_mul' := fun x₁ x₂ => by
        apply Multiplicative.toAdd.injective
        funext q
        change (if h : q.1 = p then padicCast h.symm
            (Multiplicative.toAdd x₁ + Multiplicative.toAdd x₂) else 0) =
          (if h : q.1 = p then padicCast h.symm (Multiplicative.toAdd x₁) else 0) +
          (if h : q.1 = p then padicCast h.symm (Multiplicative.toAdd x₂) else 0)
        by_cases hq : q.1 = p
        · have hqp : q = ⟨p, hp.out⟩ := Subtype.ext hq
          subst hqp; simp [padicCast_rfl]
        · simp [hq] }
  have hιp_cont : Continuous ιp :=
    continuous_ofAdd.comp (continuous_pi fun q => by
      by_cases hq : q.1 = p
      · have hqp : q = ⟨p, hp.out⟩ := Subtype.ext hq
        subst hqp
        simp only [↓reduceDIte, padicCast_rfl]
        exact continuous_toAdd
      · simp only [hq, ↓reduceDIte]
        exact continuous_const)
  have hιp_inj : Function.Injective ιp := fun x₁ x₂ h => by
    have hc := congrFun (congrArg Multiplicative.toAdd h) ⟨p, hp.out⟩
    simp only [ιp, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, ↓reduceDIte, padicCast_rfl] at hc
    exact Multiplicative.toAdd.injective hc
  let Ψp : Multiplicative (PadicInt p) →* (Ω ≃ₐ[F₀] Ω) := Ψ.comp ιp
  have hΨp_cont : Continuous Ψp := hΨ_cont.comp hιp_cont
  have hΨp_inj : Function.Injective Ψp := hΨ_inj.comp hιp_inj
  let GZ : Subgroup (Ω ≃ₐ[F₀] Ω) := Ψ.range
  let Hp : Subgroup (Ω ≃ₐ[F₀] Ω) := Ψp.range
  have hHp_le : Hp ≤ GZ := by rintro _ ⟨x, rfl⟩; exact ⟨ιp x, rfl⟩
  have hGZ_cl : IsClosed (GZ : Set (Ω ≃ₐ[F₀] Ω)) := (isCompact_range hΨ_cont).isClosed
  have hHp_cl : IsClosed (Hp : Set (Ω ≃ₐ[F₀] Ω)) := (isCompact_range hΨp_cont).isClosed
  let Kfield : IntermediateField F₀ Ω := IntermediateField.fixedField GZ
  let Lfield : IntermediateField F₀ Ω := IntermediateField.fixedField Hp
  have hKL : Kfield ≤ Lfield := IntermediateField.fixedField_antitone hHp_le
  -- Perfectness of `↥Lfield` and `↥Kfield` (inherited from `PerfectField F₀`).
  have hperf_IF : ∀ M : IntermediateField F₀ Ω, PerfectField ↥M := fun M => by
    rcases CharP.exists F₀ with ⟨q, _⟩
    have : CharP ↥M q := charP_of_injective_algebraMap (algebraMap F₀ ↥M).injective q
    rcases CharP.char_is_prime_or_zero F₀ q with hqp | rfl
    · have : Fact q.Prime := ⟨hqp⟩
      have : CharP Ω q := charP_of_injective_algebraMap (algebraMap F₀ Ω).injective q
      have : PerfectRing ↥M q := PerfectRing.ofSurjective ↥M q fun x => by
        rcases surjective_frobenius Ω q x.1 with ⟨y, hy⟩
        have hyM : y ∈ M := by
          rw [← InfiniteGalois.fixedField_fixingSubgroup M,
            IntermediateField.mem_fixedField_iff]
          intro σ hσ
          have hpow : (σ y - y) ^ q = 0 := by
            rw [sub_pow_char, ← map_pow]
            change σ (y ^ q) - y ^ q = 0
            have hy' : y ^ q = x.1 := hy
            have hfix_x : σ x.1 = x.1 :=
              (IntermediateField.mem_fixingSubgroup_iff M σ).mp hσ x.1 x.2
            rw [hy', hfix_x, sub_self]
          exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)
        exact ⟨⟨y, hyM⟩, Subtype.ext hy⟩
      exact PerfectRing.toPerfectField ↥M q
    · have : CharZero F₀ := CharP.charP_to_charZero F₀
      have : CharZero ↥M := charZero_of_injective_algebraMap (algebraMap F₀ ↥M).injective
      infer_instance
  have hL_perf : PerfectField ↥Lfield := hperf_IF Lfield
  have : PerfectField ↥Lfield := hL_perf
  have : PerfectField ↥Kfield := hperf_IF Kfield
  -- Absolute Galois group isomorphisms for `Lfield` and `Kfield`.
  have hgal_IF : ∀ (M : IntermediateField F₀ Ω) [PerfectField ↥M] (S : Subgroup (Ω ≃ₐ[F₀] Ω)),
      IsClosed (S : Set (Ω ≃ₐ[F₀] Ω)) → M = IntermediateField.fixedField S →
      Nonempty (Field.absoluteGaloisGroup ↥M ≃ₜ* ↥S) := by
    intro M _ S hScl hMS
    have : Algebra.IsAlgebraic ↥M Ω := Algebra.IsAlgebraic.tower_top (K := F₀) (L := ↥M) (A := Ω)
    have : IsAlgClosure ↥M Ω := { isAlgClosed := inferInstance, isAlgebraic := inferInstance }
    have hrng : (IsScalarTower.toAlgHom F₀ ↥M Ω).fieldRange = M := by
      ext x
      exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    have hfix : (IsScalarTower.toAlgHom F₀ ↥M Ω).fieldRange.fixingSubgroup = S := by
      rw [hrng, hMS]
      exact InfiniteGalois.fixingSubgroup_fixedField ⟨S, hScl⟩
    exact ⟨((absGaloisGroupEquiv ↥M Ω).trans (galTowerTopEquiv F₀ ↥M Ω)).trans
      { (MulEquiv.subgroupCongr hfix) with
        continuous_toFun := Continuous.subtype_mk continuous_subtype_val fun u => hfix ▸ u.2
        continuous_invFun :=
          Continuous.subtype_mk continuous_subtype_val fun u => hfix.symm ▸ u.2 }⟩
  rcases hgal_IF Lfield Hp hHp_cl rfl with ⟨eGalL⟩
  have : T2Space ↥Hp := inferInstance
  let eHp : ↥Hp ≃ₜ* Multiplicative (PadicInt p) :=
    (continuousMulEquivOfBijective Ψp.rangeRestrict
      ⟨fun _ _ h => hΨp_inj (congrArg Subtype.val h), Ψp.rangeRestrict_surjective⟩
      (Continuous.subtype_mk hΨp_cont _)).symm
  have hL_zp : HasZpAbsoluteGaloisGroup p ↥Lfield := ⟨eGalL.trans eHp⟩
  have : T2Space ↥GZ := inferInstance
  let eGZ : ↥GZ ≃ₜ* Multiplicative ZHat :=
    (continuousMulEquivOfBijective Ψ.rangeRestrict
      ⟨fun _ _ h => hΨ_inj (congrArg Subtype.val h), Ψ.rangeRestrict_surjective⟩
      (Continuous.subtype_mk hΨ_cont _)).symm
  -- Realize `Kfield` as a `Subfield ↥Lfield`.
  let Ksub : Subfield ↥Lfield :=
    { carrier := {x : ↥Lfield | x.1 ∈ Kfield}
      zero_mem' := Kfield.zero_mem
      one_mem' := Kfield.one_mem
      add_mem' := fun {_ _} ha hb => Kfield.add_mem ha hb
      neg_mem' := fun {_} ha => Kfield.neg_mem ha
      mul_mem' := fun {_ _} ha hb => Kfield.mul_mem ha hb
      inv_mem' := fun {_} ha => Kfield.inv_mem ha }
  have halg_KL : Algebra.IsAlgebraic ↥Ksub ↥Lfield := by
    have : Algebra.IsAlgebraic F₀ ↥Lfield :=
      Algebra.IsAlgebraic.tower_bot (K := F₀) (L := ↥Lfield) (A := Ω)
    let ιFK : F₀ →+* ↥Ksub :=
      { toFun := fun c => ⟨algebraMap F₀ ↥Lfield c, Kfield.algebraMap_mem c⟩
        map_zero' := Subtype.ext (map_zero _)
        map_one' := Subtype.ext (map_one _)
        map_add' := fun a b => Subtype.ext (map_add _ a b)
        map_mul' := fun a b => Subtype.ext (map_mul _ a b) }
    refine ⟨fun x => ?_⟩
    rcases Algebra.IsAlgebraic.isAlgebraic (R := F₀) x with ⟨P, hP0, hPx⟩
    refine ⟨P.map ιFK, Polynomial.map_ne_zero hP0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap ↥Ksub ↥Lfield).comp ιFK = algebraMap F₀ ↥Lfield :=
      RingHom.ext fun _ => rfl
    rw [hcomp, ← Polynomial.aeval_def]
    exact hPx
  have hKsub_qf : IsQuasiFiniteField ↥Ksub := by
    rcases hgal_IF Kfield GZ hGZ_cl rfl with ⟨eGalKf⟩
    let eKK : ↥Ksub ≃+* ↥Kfield :=
      { toFun := fun c => ⟨c.1.1, c.2⟩
        invFun := fun z => ⟨⟨z.1, hKL z.2⟩, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    have : Algebra.IsAlgebraic ↥Kfield Ω :=
      Algebra.IsAlgebraic.tower_top (K := F₀) (L := ↥Kfield) (A := Ω)
    have : IsAlgClosure ↥Kfield Ω :=
      { isAlgClosed := inferInstance, isAlgebraic := inferInstance }
    have : PerfectField ↥Ksub :=
      perfectField_of_fixed_subfield
        (Set.range fun σ : ↥GZ => σ.1.toRingEquiv.toRingHom) Ksub fun x => by
          change x.1 ∈ IntermediateField.fixedField GZ ↔ _
          rw [IntermediateField.mem_fixedField_iff]
          exact ⟨fun h _ ⟨σ, hσ⟩ => hσ ▸ h σ.1 σ.2, fun h σ hσ => h _ ⟨⟨σ, hσ⟩, rfl⟩⟩
    set ΩK := AlgebraicClosure ↥Ksub
    have : IsGalois ↥Ksub ΩK := isGalois_of_perfect_closure ↥Ksub ΩK
    have : IsGalois ↥Kfield Ω := isGalois_of_perfect_closure ↥Kfield Ω
    let eΩ : ΩK ≃+* Ω := IsAlgClosure.equivOfEquiv ΩK Ω eKK
    have heΩ : ∀ c : ↥Ksub, eΩ (algebraMap ↥Ksub ΩK c) = (eKK c).1 :=
      IsAlgClosure.equivOfEquiv_algebraMap ΩK Ω eKK
    have heΩs : ∀ u : ↥Kfield, eΩ.symm u.1 = algebraMap ↥Ksub ΩK (eKK.symm u) :=
      IsAlgClosure.equivOfEquiv_symm_algebraMap ΩK Ω eKK
    let fwd : (ΩK ≃ₐ[↥Ksub] ΩK) →* (Ω ≃ₐ[↥Kfield] Ω) :=
      { toFun := fun σ =>
          { (eΩ.symm.trans (σ.toRingEquiv.trans eΩ)) with
            commutes' := fun u => by
              change eΩ (σ (eΩ.symm u.1)) = u.1
              rw [heΩs, σ.commutes, heΩ, eKK.apply_symm_apply] }
        map_one' := AlgEquiv.ext fun z => eΩ.apply_symm_apply z
        map_mul' := fun σ τ => AlgEquiv.ext fun z => by
          change eΩ (σ (τ (eΩ.symm z))) = eΩ (σ (eΩ.symm (eΩ (τ (eΩ.symm z)))))
          rw [eΩ.symm_apply_apply] }
    have hbij : Function.Bijective fwd :=
      ⟨fun σ τ h => AlgEquiv.ext fun w => eΩ.injective (by
          have hw := AlgEquiv.congr_fun h (eΩ w)
          change eΩ (σ (eΩ.symm (eΩ w))) = eΩ (τ (eΩ.symm (eΩ w))) at hw
          rwa [eΩ.symm_apply_apply] at hw),
        fun ρ =>
          ⟨{ (eΩ.trans (ρ.toRingEquiv.trans eΩ.symm)) with
              commutes' := fun c => by
                change eΩ.symm (ρ (eΩ (algebraMap ↥Ksub ΩK c))) = algebraMap ↥Ksub ΩK c
                rw [heΩ, show ρ (eKK c).1 = (eKK c).1 from ρ.commutes (eKK c),
                  heΩs, eKK.symm_apply_apply] },
            AlgEquiv.ext fun z => by
              change eΩ (eΩ.symm (ρ (eΩ (eΩ.symm z)))) = ρ z
              rw [eΩ.apply_symm_apply, eΩ.apply_symm_apply]⟩⟩
    have hcont : Continuous fwd :=
      continuous_of_continuousAt_one fwd (Filter.tendsto_def.mpr fun U hU => by
        rw [map_one, krullTopology_mem_nhds_one_iff] at hU
        rcases hU with ⟨E, hEfin, hEU⟩
        have : FiniteDimensional ↥Kfield ↥E := hEfin
        let b := Module.Basis.ofVectorSpace ↥Kfield ↥E
        have : Finite (Module.Basis.ofVectorSpaceIndex ↥Kfield ↥E) := Module.Finite.finite_basis b
        let s : Set ΩK := Set.range fun i => eΩ.symm (b i : Ω)
        have hs_fin : s.Finite := Set.finite_range _
        let EK : IntermediateField ↥Ksub ΩK :=
          IntermediateField.adjoin ↥Ksub (hs_fin.toFinset : Set ΩK)
        have : FiniteDimensional ↥Ksub ↥EK :=
          IntermediateField.finiteDimensional_adjoin fun w _ =>
            (Algebra.IsAlgebraic.isAlgebraic (R := ↥Ksub) w).isIntegral
        refine Filter.mem_of_superset (EK.fixingSubgroup_isOpen.mem_nhds EK.fixingSubgroup.one_mem)
          fun σ hσ => hEU ?_
        rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
        let Esub : Submodule ↥Kfield ↥E :=
          { carrier := {y : ↥E | (fwd σ) y.1 = y.1}
            zero_mem' := map_zero (fwd σ)
            add_mem' := fun {y₁ y₂} h₁ h₂ => by
              change (fwd σ) (y₁.1 + y₂.1) = y₁.1 + y₂.1; rw [map_add, h₁, h₂]
            smul_mem' := fun c {y} hy => by
              change (fwd σ) (c • y).1 = (c • y).1
              have hcy : (c • y).1 = c.1 * y.1 := rfl
              rw [hcy, map_mul, show (fwd σ) c.1 = c.1 from (fwd σ).commutes c, hy] }
        have htop : Esub = ⊤ := top_unique (b.span_eq ▸ Submodule.span_le.mpr (by
          rintro _ ⟨i, rfl⟩
          change eΩ (σ (eΩ.symm (b i : Ω))) = (b i : Ω)
          rw [hσ (eΩ.symm (b i : Ω))
            (IntermediateField.subset_adjoin ↥Ksub _ (hs_fin.mem_toFinset.mpr ⟨i, rfl⟩)),
            eΩ.apply_symm_apply]))
        exact fun y hy => show (⟨y, hy⟩ : ↥E) ∈ Esub from htop ▸ Submodule.mem_top)
    have : T2Space (Ω ≃ₐ[↥Kfield] Ω) := gal_t2Space ↥Kfield Ω
    let eGalKK : (ΩK ≃ₐ[↥Ksub] ΩK) ≃ₜ* (Ω ≃ₐ[↥Kfield] Ω) :=
      continuousMulEquivOfBijective fwd hbij hcont
    exact ⟨((((absGaloisGroupEquiv ↥Ksub ΩK).trans eGalKK).trans
      (absGaloisGroupEquiv ↥Kfield Ω).symm).trans eGalKf).trans eGZ⟩
  have hdesc : AdmitsAlgebraicQuasiFiniteSubfield ↥Lfield := ⟨Ksub, halg_KL, hKsub_qf⟩
  -- Full procyclic descent spectrum `{S | (∀ r ∈ S, r.Prime) ∧ p ∈ S}` from downward closure!
  rcases procyclicDescentSpectrum_downward_closed p ↥Lfield hL_zp with
    ⟨_, hp_in, hdown, hall_iff⟩
  have hall_mem : {r : ℕ | r.Prime} ∈ ProcyclicDescentSpectrum ↥Lfield := hall_iff.mp hdesc
  have hspec : ProcyclicDescentSpectrum ↥Lfield = {S : Set ℕ | (∀ r ∈ S, r.Prime) ∧ p ∈ S} := by
    ext S
    exact ⟨fun hS => ⟨hS.1, hp_in S hS⟩,
      fun ⟨hSpr, hpS⟩ => hdown {r : ℕ | r.Prime} S hall_mem hSpr hpS⟩
  exact ⟨Lfield, hL_perf, hL_zp, hdesc, hspec⟩

/-- Existence of perfect `ℤ_[p]`-fields in every prime characteristic `q` (including `q = p`), each
satisfying `AdmitsAlgebraicQuasiFiniteSubfield` and realizing the full procyclic descent spectrum
`{S : Set ℕ | (∀ r ∈ S, r.Prime) ∧ p ∈ S}`. -/
theorem finiteFieldClosure_exists_zp_field (q p : ℕ) [Fact q.Prime] [Fact p.Prime] :
    ∃ L : IntermediateField (ZMod q) (AlgebraicClosure (ZMod q)),
      CharP ↥L q ∧
      PerfectField ↥L ∧
      HasZpAbsoluteGaloisGroup p ↥L ∧
      AdmitsAlgebraicQuasiFiniteSubfield ↥L ∧
      ProcyclicDescentSpectrum ↥L = {S : Set ℕ | (∀ r ∈ S, r.Prime) ∧ p ∈ S} := by
  rcases finiteField_isQuasiFiniteField q with ⟨φq⟩
  have : IsAlgClosure (ZMod q) (AlgebraicClosure (ZMod q)) :=
    { isAlgClosed := inferInstance, isAlgebraic := inferInstance }
  let eZ : Multiplicative ZHat ≃ₜ*
      (AlgebraicClosure (ZMod q) ≃ₐ[ZMod q] AlgebraicClosure (ZMod q)) :=
    φq.symm.trans (absGaloisGroupEquiv (ZMod q) (AlgebraicClosure (ZMod q)))
  rcases exists_zp_field_of_zhat_embedding (ZMod q) p eZ.toMonoidHom eZ.continuous eZ.injective
    with ⟨L, hperf, hzp, hdesc, hspec⟩
  exact ⟨L, charP_of_injective_algebraMap (algebraMap (ZMod q) ↥L).injective q,
    hperf, hzp, hdesc, hspec⟩

/-- Lifting-the-exponent lemma for the canonical `r`-adic cyclotomic multipliers (`u_2 = 5` modulo
`2 ^ (k + 2)` and `u_r = 1 + r` modulo `r ^ (k + 1)` for odd primes `r`): whenever `k ≥ 1` and
`u_r ^ d ≡ 1` modulo the corresponding prime power, `r ^ k ∣ d`. -/
private lemma lte_cyclotomic_order_dvd {r k d : ℕ} (hr : r.Prime) (hk : 1 ≤ k) :
    let m : ℕ := if r = 2 then 2 ^ (k + 2) else r ^ (k + 1)
    let u : ℕ := if r = 2 then 5 else 1 + r
    Nat.Coprime u m ∧ (u ^ d ≡ 1 [MOD m] → r ^ k ∣ d) := by
  by_cases hr2 : r = 2
  · subst hr2
    simp only [↓reduceIte]
    have hlte2 : ∀ j : ℕ, ∃ t : ℕ, ¬ 2 ∣ t ∧ 5 ^ (2 ^ j) = 1 + 2 ^ (j + 2) * t := by
      intro j
      induction j with
      | zero => exact ⟨1, by omega, by norm_num⟩
      | succ j ih =>
        rcases ih with ⟨t, ht, hj⟩
        refine ⟨t + 2 ^ (j + 1) * t ^ 2, ?_, ?_⟩
        · intro hd
          have h2 : 2 ∣ 2 ^ (j + 1) * t ^ 2 :=
            dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
          exact ht ((Nat.dvd_add_left h2).mp hd)
        · rw [pow_succ, pow_mul, hj]
          ring
    have hcop : Nat.Coprime 5 (2 ^ (k + 2)) :=
      Nat.Coprime.pow_right (k + 2) (by norm_num)
    refine ⟨hcop, fun hmod => ?_⟩
    let v : (ZMod (2 ^ (k + 2)))ˣ := ZMod.unitOfCoprime 5 hcop
    have hv_pow : ∀ n : ℕ, v ^ n = 1 ↔ 5 ^ n ≡ 1 [MOD 2 ^ (k + 2)] := fun n => by
      rw [Units.ext_iff, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one,
        ← Nat.cast_pow, ← Nat.cast_one (R := ZMod (2 ^ (k + 2))), ZMod.natCast_eq_natCast_iff]
    have hv_2k : v ^ (2 ^ k) = 1 := (hv_pow (2 ^ k)).mpr (by
      rcases hlte2 k with ⟨t, _, ht⟩
      rw [ht, Nat.ModEq]
      simp [Nat.add_mul_mod_self_left])
    have hv_prev : v ^ (2 ^ (k - 1)) ≠ 1 := fun h1 => by
      have hm := (hv_pow (2 ^ (k - 1))).mp h1
      rcases hlte2 (k - 1) with ⟨t, ht, ht_eq⟩
      rw [show k - 1 + 2 = k + 1 by omega] at ht_eq
      have hdvd : 2 ^ (k + 2) ∣ 2 ^ (k + 1) * t := by
        have h0 : (1 + 2 ^ (k + 1) * t) % 2 ^ (k + 2) = 1 % 2 ^ (k + 2) := ht_eq ▸ hm
        have h1lt : 1 < 2 ^ (k + 2) := one_lt_pow₀ (by omega) (by omega)
        have := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 1 + 2 ^ (k + 1) * t)).mp h0.symm
        simpa using this
      rw [show 2 ^ (k + 2) = 2 ^ (k + 1) * 2 by ring] at hdvd
      exact ht ((Nat.mul_dvd_mul_iff_left (by positivity)).mp hdvd)
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hv_2k) with
      ⟨j, hjle, hj⟩
    have hjk : j = k := by
      by_contra hjne
      have hle' : j ≤ k - 1 := by omega
      refine hv_prev ?_
      have hvp : v ^ (2 ^ j) = 1 := hj ▸ pow_orderOf_eq_one v
      have heq_p : 2 ^ (k - 1) = 2 ^ j * 2 ^ (k - 1 - j) := by
        rw [← pow_add, show j + (k - 1 - j) = k - 1 by omega]
      rw [heq_p, pow_mul, hvp, one_pow]
    rw [← hjk, ← hj]
    exact orderOf_dvd_of_pow_eq_one ((hv_pow d).mpr hmod)
  · simp only [hr2, ↓reduceIte]
    have hr_ge3 : 3 ≤ r := by
      have := hr.two_le
      omega
    have hlter : ∀ j : ℕ, ∃ t : ℕ, ¬ r ∣ t ∧ (1 + r) ^ (r ^ j) = 1 + r ^ (j + 1) * t := by
      intro j
      induction j with
      | zero => exact ⟨1, hr.not_dvd_one, by simp⟩
      | succ j ih =>
        rcases ih with ⟨t, ht, hj⟩
        set A : ℕ := r ^ (j + 1) * t
        have hbin : (1 + A) ^ r = ∑ i ∈ Finset.range (r + 1), A ^ i * r.choose i := by
          rw [add_comm 1 A, add_pow A 1 r]
          exact Finset.sum_congr rfl fun i _ => by rw [one_pow, mul_one, Nat.cast_id]
        have hsplit : ∑ i ∈ Finset.range (r + 1), A ^ i * r.choose i =
            1 + r * A + A ^ 2 * r.choose 2 +
              ∑ i ∈ (Finset.range (r + 1)).filter (fun i => 3 ≤ i), A ^ i * r.choose i := by
          have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range (r + 1))
            (fun i => 3 ≤ i) (fun i => A ^ i * r.choose i)).symm
          have hlt3 : (Finset.range (r + 1)).filter (fun i => ¬ 3 ≤ i) = {0, 1, 2} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
              Finset.mem_singleton]
            omega
          have h012 : (0 : ℕ) ∉ ({1, 2} : Finset ℕ) := by simp
          have h12 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by simp
          rw [hpart, hlt3, Finset.sum_insert h012, Finset.sum_insert h12, Finset.sum_singleton,
            Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one]
          ring
        have hd_term2 : r ^ (j + 3) ∣ A ^ 2 * r.choose 2 := by
          have hr_ch2 : r ∣ r.choose 2 := by
            rw [Nat.choose_two_right]
            have h2dvd : 2 ∣ r - 1 := by
              rcases hr.eq_two_or_odd with rfl | hodd
              · exact False.elim (hr2 rfl)
              · omega
            rcases h2dvd with ⟨c, hc⟩
            rw [hc, show r * (2 * c) = 2 * (r * c) by ring,
              Nat.mul_div_cancel_left _ (by omega)]
            exact dvd_mul_right r c
          have hA2 : r ^ (j + 2) ∣ A ^ 2 := by
            simp only [A, mul_pow, ← pow_mul]
            exact dvd_mul_of_dvd_left (pow_dvd_pow r (by omega)) _
          rw [show r ^ (j + 3) = r ^ (j + 2) * r by ring]
          exact mul_dvd_mul hA2 hr_ch2
        have hd_rest : r ^ (j + 3) ∣
            ∑ i ∈ (Finset.range (r + 1)).filter (fun i => 3 ≤ i), A ^ i * r.choose i := by
          refine Finset.dvd_sum fun i hi => ?_
          have hi3 : 3 ≤ i := (Finset.mem_filter.mp hi).2
          have hle_exp : j + 3 ≤ (j + 1) * i := by nlinarith
          have hAi : r ^ (j + 3) ∣ A ^ i := by
            simp only [A, mul_pow, ← pow_mul]
            exact dvd_mul_of_dvd_left (pow_dvd_pow r hle_exp) _
          exact dvd_mul_of_dvd_left hAi _
        rcases dvd_add hd_term2 hd_rest with ⟨s, hs⟩
        refine ⟨t + r * s, ?_, ?_⟩
        · intro hd
          exact ht ((Nat.dvd_add_left (dvd_mul_right r s)).mp hd)
        · rw [pow_succ, pow_mul, hj, hbin, hsplit, add_assoc (1 + r * A), hs]
          simp only [A]
          ring
    have hcop : Nat.Coprime (1 + r) (r ^ (k + 1)) := by
      refine Nat.Coprime.pow_right (k + 1) ((hr.coprime_iff_not_dvd.mpr ?_).symm)
      intro hd
      exact hr.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl r)).mpr hd)
    refine ⟨hcop, fun hmod => ?_⟩
    let v : (ZMod (r ^ (k + 1)))ˣ := ZMod.unitOfCoprime (1 + r) hcop
    have hv_pow : ∀ n : ℕ, v ^ n = 1 ↔ (1 + r) ^ n ≡ 1 [MOD r ^ (k + 1)] := fun n => by
      rw [Units.ext_iff, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one,
        ← Nat.cast_pow, ← Nat.cast_one (R := ZMod (r ^ (k + 1))), ZMod.natCast_eq_natCast_iff]
    have hv_rk : v ^ (r ^ k) = 1 := (hv_pow (r ^ k)).mpr (by
      rcases hlter k with ⟨t, _, ht⟩
      rw [ht, Nat.ModEq]
      simp [Nat.add_mul_mod_self_left])
    have hv_prev : v ^ (r ^ (k - 1)) ≠ 1 := fun h1 => by
      have hm := (hv_pow (r ^ (k - 1))).mp h1
      rcases hlter (k - 1) with ⟨t, ht, ht_eq⟩
      rw [show k - 1 + 1 = k by omega] at ht_eq
      have hdvd : r ^ (k + 1) ∣ r ^ k * t := by
        have h0 : (1 + r ^ k * t) % r ^ (k + 1) = 1 % r ^ (k + 1) := ht_eq ▸ hm
        have := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 1 + r ^ k * t)).mp h0.symm
        simpa using this
      rw [pow_succ] at hdvd
      exact ht ((Nat.mul_dvd_mul_iff_left (pow_pos hr.pos k)).mp hdvd)
    rcases (Nat.dvd_prime_pow hr).mp (orderOf_dvd_of_pow_eq_one hv_rk) with ⟨j, hjle, hj⟩
    have hjk : j = k := by
      by_contra hjne
      have hle' : j ≤ k - 1 := by omega
      refine hv_prev ?_
      have hvp : v ^ (r ^ j) = 1 := hj ▸ pow_orderOf_eq_one v
      have heq_p : r ^ (k - 1) = r ^ j * r ^ (k - 1 - j) := by
        rw [← pow_add, show j + (k - 1 - j) = k - 1 by omega]
      rw [heq_p, pow_mul, hvp, one_pow]
    rw [← hjk, ← hj]
    exact orderOf_dvd_of_pow_eq_one ((hv_pow d).mpr hmod)

/-- Existence of a single automorphism `τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ` realizing
arbitrarily high prime-power orders `r ^ k` on finite cyclotomic extensions for every prime `r`
simultaneously, inducing a continuous embedding `Multiplicative ZHat` into the absolute Galois
group of `ℚ`. -/
private lemma exists_universal_cyclotomic_aut_rat :
    ∃ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      ∀ (r : ℕ), r.Prime → ∀ k : ℕ,
        ∃ (E : IntermediateField ℚ (AlgebraicClosure ℚ)),
          ∃ (_ : FiniteDimensional ℚ E) (_ : Normal ℚ E),
            r ^ k ∣ orderOf (AlgEquiv.restrictNormalHom E τ) := by
  classical
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := isAlgClosure_algClosureRat
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := isAlgebraic_algClosureRat
  have : IsGalois ℚ (AlgebraicClosure ℚ) := isGalois_algClosureRat
  let Ω := AlgebraicClosure ℚ
  have : IsGalois ℚ Ω := isGalois_algClosureRat
  let modOf : ℕ → ℕ → ℕ := fun r k => if r = 2 then 2 ^ (k + 2) else r ^ (k + 1)
  let multOf : ℕ → ℕ := fun r => if r = 2 then 5 else 1 + r
  let idx := {r : ℕ // r.Prime} × ℕ
  let C : idx → Set (Ω ≃ₐ[ℚ] Ω) := fun i =>
    {τ | ∀ ζ : Ω, IsPrimitiveRoot ζ (modOf i.1.1 (i.2 + 1)) → τ ζ = ζ ^ multOf i.1.1}
  have hC_closed : ∀ i : idx, IsClosed (C i) := fun i => by
    have heq : C i = ⋂ (ζ : Ω) (_ : IsPrimitiveRoot ζ (modOf i.1.1 (i.2 + 1))),
        {τ : Ω ≃ₐ[ℚ] Ω | τ ζ = ζ ^ multOf i.1.1} := by
      ext τ; simp [C]
    rw [heq]
    refine isClosed_iInter fun ζ => isClosed_iInter fun _ => ?_
    -- `{τ | τ ζ = ζ ^ multOf i.1.1}` has open complement in the Krull topology!
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro τ₀ hτ₀
    let F : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ ({ζ} : Set Ω)
    have : FiniteDimensional ℚ F :=
      IntermediateField.adjoin.finiteDimensional
        ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) ζ).isIntegral)
    let W : Set (Ω ≃ₐ[ℚ] Ω) := (fun τ => τ₀⁻¹ * τ) ⁻¹' (F.fixingSubgroup : Set (Ω ≃ₐ[ℚ] Ω))
    have hWo : IsOpen W := F.fixingSubgroup_isOpen.preimage (continuous_const.mul continuous_id)
    have hτW : τ₀ ∈ W := by change τ₀⁻¹ * τ₀ ∈ F.fixingSubgroup; simp
    refine Filter.mem_of_superset (hWo.mem_nhds hτW) fun τ hτ hmem => hτ₀ ?_
    have hfix : (τ₀⁻¹ * τ) ζ = ζ :=
      (IntermediateField.mem_fixingSubgroup_iff F (τ₀⁻¹ * τ)).mp hτ ζ
        (IntermediateField.mem_adjoin_simple_self ℚ ζ)
    have heqτ : τ ζ = τ₀ ζ := by
      have := congrArg τ₀ hfix
      change τ₀ (τ₀.symm (τ ζ)) = τ₀ ζ at this
      rwa [τ₀.apply_symm_apply] at this
    exact heqτ.symm.trans hmem
  -- Finite intersection property via CRT and irreducibility of `Polynomial.cyclotomic N ℚ`!
  have hcrt_finset : ∀ (R : Finset {r : ℕ // r.Prime}) (K : ℕ), 1 ≤ K →
      ∃ U : ℕ, Nat.Coprime U (∏ r ∈ R, modOf r.1 K) ∧
        ∀ r ∈ R, U ≡ multOf r.1 [MOD modOf r.1 K] := by
    intro R K hK
    induction R using Finset.induction_on with
    | empty => exact ⟨1, by simp, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    | insert r₀ R hr₀ ih =>
      rcases ih with ⟨U₀, hcop₀, hmod₀⟩
      set M₀ := modOf r₀.1 K
      set P := ∏ r ∈ R, modOf r.1 K
      have hcop_MP : Nat.Coprime M₀ P := by
        refine Nat.Coprime.prod_right fun r hr => ?_
        have hne : r₀.1 ≠ r.1 := fun h => hr₀ (Subtype.ext h ▸ hr)
        by_cases h0 : r₀.1 = 2 <;> by_cases h1 : r.1 = 2
        · exact False.elim (hne (h0.trans h1.symm))
        · simp only [M₀, modOf, h0, h1, ↓reduceIte]
          exact Nat.coprime_pow_primes _ _ Nat.prime_two r.2 (h0 ▸ hne)
        · simp only [M₀, modOf, h0, h1, ↓reduceIte]
          exact Nat.coprime_pow_primes _ _ r₀.2 Nat.prime_two (h1 ▸ hne)
        · simp only [M₀, modOf, h0, h1, ↓reduceIte]
          exact Nat.coprime_pow_primes _ _ r₀.2 r.2 hne
      let crt := Nat.chineseRemainder hcop_MP (multOf r₀.1) U₀
      refine ⟨crt.1, ?_, fun r hr => ?_⟩
      · rw [Finset.prod_insert hr₀, Nat.coprime_mul_iff_right]
        have hcop_mod : ∀ {a b m : ℕ}, a ≡ b [MOD m] → Nat.Coprime b m → Nat.Coprime a m :=
          fun {a b m} hm hc => by
            have hmeq : a % m = b % m := hm
            rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmeq, ← Nat.gcd_rec, Nat.gcd_comm]
            exact hc
        have hc0 : Nat.Coprime (multOf r₀.1) M₀ := (lte_cyclotomic_order_dvd (d := 0) r₀.2 hK).1
        exact ⟨hcop_mod crt.2.1 hc0, hcop_mod crt.2.2 hcop₀⟩
      · rcases Finset.mem_insert.mp hr with rfl | hrR
        · exact crt.2.1
        · exact (crt.2.2.of_dvd (Finset.dvd_prod_of_mem (fun x => modOf x.1 K) hrR)).trans
            (hmod₀ r hrR)
  have hC_fip : ∀ s : Finset idx, (⋂ i ∈ s, C i).Nonempty := fun s => by
    let R : Finset {r : ℕ // r.Prime} := s.image Prod.fst
    let K : ℕ := s.sup (fun i => i.2 + 1) + 1
    have hK : 1 ≤ K := Nat.succ_pos _
    rcases hcrt_finset R K hK with ⟨U, hcopU, hmodU⟩
    set N : ℕ := ∏ r ∈ R, modOf r.1 K
    have hN_pos : 0 < N := Finset.prod_pos fun r _ => by
      by_cases h2 : r.1 = 2 <;> simp [modOf, h2, pow_pos r.2.pos]
    have : NeZero N := ⟨hN_pos.ne'⟩
    have : NeZero (N : Ω) := ⟨Nat.cast_ne_zero.mpr hN_pos.ne'⟩
    have hdeg : (Polynomial.cyclotomic N Ω).degree ≠ 0 :=
      (Polynomial.degree_cyclotomic_pos N Ω hN_pos).ne'
    rcases IsAlgClosed.exists_root _ hdeg with ⟨ζN, hζN_rt⟩
    have hζN : IsPrimitiveRoot ζN N := (Polynomial.isRoot_cyclotomic_iff (n := N)).mp hζN_rt
    have hζNU : IsPrimitiveRoot (ζN ^ U) N := hζN.pow_of_coprime U hcopU
    have hmp : minpoly ℚ ζN = Polynomial.cyclotomic N ℚ :=
      (minpoly.eq_of_irreducible_of_monic (Polynomial.cyclotomic.irreducible_rat hN_pos)
        (by
          rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
          exact hζN_rt)
        (Polynomial.cyclotomic.monic N ℚ)).symm
    have hζN_int : IsIntegral ℚ ζN := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) ζN).isIntegral
    let FN : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ ({ζN} : Set Ω)
    have : FiniteDimensional ℚ ↥FN := IntermediateField.adjoin.finiteDimensional hζN_int
    let pb := IntermediateField.adjoin.powerBasis hζN_int
    let ζU_FN : ↥FN := ⟨ζN ^ U, pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζN) U⟩
    have haev_U : Polynomial.aeval ζU_FN (minpoly ℚ pb.gen) = 0 := by
      apply Subtype.ext
      have hmp' : minpoly ℚ pb.gen = Polynomial.cyclotomic N ℚ := by
        rw [IntermediateField.adjoin.powerBasis_gen hζN_int,
          ← minpoly.algebraMap_eq FN.val.injective]
        exact hmp
      rw [hmp']
      change (FN.val.toRingHom (Polynomial.aeval ζU_FN (Polynomial.cyclotomic N ℚ))) = 0
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
      have hcomp : FN.val.toRingHom.comp (algebraMap ℚ ↥FN) = algebraMap ℚ Ω :=
        RingHom.ext fun _ => rfl
      rw [hcomp, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
      exact (Polynomial.isRoot_cyclotomic_iff (n := N)).mpr hζNU
    let homFN : ↥FN →ₐ[ℚ] ↥FN := pb.lift ζU_FN haev_U
    have hFN_norm : Normal ℚ ↥FN :=
      ((InfiniteGalois.normal_iff_isGalois FN).mp ⟨fun σ hσ ρ => by
        rw [IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
        have hρζ : ρ.symm ζN ∈ FN := by
          have hpow1 : (ρ.symm ζN) ^ N = 1 := by
            rw [← map_pow, hζN.pow_eq_one, map_one]
          rcases hζN.eq_pow_of_pow_eq_one hpow1 with ⟨j, _, hj⟩
          rw [← hj]
          exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζN) j
        let Efix : IntermediateField ℚ Ω :=
          { carrier := {x | ρ (σ (ρ.symm x)) = x}
            algebraMap_mem' := fun q => by
              change ρ (σ (ρ.symm (algebraMap ℚ Ω q))) = algebraMap ℚ Ω q
              rw [ρ.symm.commutes, σ.commutes, ρ.commutes]
            zero_mem' := by change ρ (σ (ρ.symm 0)) = 0; simp
            one_mem' := by change ρ (σ (ρ.symm 1)) = 1; simp
            add_mem' := fun {_ _} ha hb => by
              change ρ (σ (ρ.symm (_ + _))) = _
              rw [map_add, map_add, map_add, ha, hb]
            mul_mem' := fun {_ _} ha hb => by
              change ρ (σ (ρ.symm (_ * _))) = _
              rw [map_mul, map_mul, map_mul, ha, hb]
            inv_mem' := fun {_} ha => by
              change ρ (σ (ρ.symm (_⁻¹))) = _
              rw [map_inv₀, map_inv₀, map_inv₀, ha] }
        have hle : FN ≤ Efix := by
          rw [IntermediateField.adjoin_le_iff]
          intro x hx
          rw [Set.mem_singleton_iff.mp hx]
          change ρ (σ (ρ.symm ζN)) = ζN
          rw [hσ (ρ.symm ζN) hρζ, ρ.apply_symm_apply]
        exact fun x hx => hle hx⟩).to_normal
    let σFN : ↥FN ≃ₐ[ℚ] ↥FN := AlgEquiv.ofBijective homFN
      ⟨homFN.toRingHom.injective, LinearMap.injective_iff_surjective.mp homFN.toRingHom.injective⟩
    rcases AlgEquiv.restrictNormalHom_surjective Ω σFN with ⟨τ, hτ⟩
    have hτζN : τ ζN = ζN ^ U := by
      have hc : τ ζN = ((AlgEquiv.restrictNormalHom FN τ)
          ⟨ζN, IntermediateField.mem_adjoin_simple_self ℚ ζN⟩).1 :=
        (AlgEquiv.restrictNormal_commutes τ FN
          ⟨ζN, IntermediateField.mem_adjoin_simple_self ℚ ζN⟩).symm
      rw [hτ] at hc
      have hgen : σFN pb.gen = ζU_FN := pb.lift_gen ζU_FN haev_U
      rw [IntermediateField.adjoin.powerBasis_gen hζN_int] at hgen
      exact hc.trans (congrArg Subtype.val hgen)
    refine ⟨τ, Set.mem_iInter₂.mpr fun i hi ζ hζ => ?_⟩
    have hrR : i.1 ∈ R := Finset.mem_image.mpr ⟨i, hi, rfl⟩
    have hkle : i.2 + 1 ≤ K :=
      Nat.le_succ_of_le (Finset.le_sup (f := fun j : idx => j.2 + 1) hi)
    have hd_mod : modOf i.1.1 (i.2 + 1) ∣ modOf i.1.1 K := by
      by_cases h2 : i.1.1 = 2 <;>
        simp only [modOf, h2, ↓reduceIte] <;>
        exact pow_dvd_pow _ (by omega)
    have hd_N : modOf i.1.1 (i.2 + 1) ∣ N :=
      dvd_trans hd_mod (Finset.dvd_prod_of_mem (fun r : {r : ℕ // r.Prime} => modOf r.1 K) hrR)
    have hζN_pow : ζ ^ N = 1 := by
      rcases hd_N with ⟨c, hc⟩
      rw [hc, pow_mul, hζ.pow_eq_one, one_pow]
    rcases hζN.eq_pow_of_pow_eq_one hζN_pow with ⟨j, _, rfl⟩
    have hU_mod : U ≡ multOf i.1.1 [MOD modOf i.1.1 (i.2 + 1)] :=
      (hmodU i.1 hrR).of_dvd hd_mod
    rw [map_pow, hτζN, ← pow_mul, mul_comm U j, pow_mul]
    set m := modOf i.1.1 (i.2 + 1)
    have hpow_mod : ∀ a : ℕ, (ζN ^ j) ^ a = (ζN ^ j) ^ (a % m) := fun a => by
      conv_lhs => rw [← Nat.div_add_mod a m, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    rw [hpow_mod U, hpow_mod (multOf i.1.1)]
    have hmeq : U % m = multOf i.1.1 % m := hU_mod
    rw [hmeq]
  rcases CompactSpace.iInter_nonempty hC_closed hC_fip with ⟨τ, hτ_all⟩
  refine ⟨τ, fun r hr k => ?_⟩
  let k' : ℕ := k + 1
  set m := modOf r k'
  have hm_pos : 0 < m := by by_cases h2 : r = 2 <;> simp [m, modOf, h2, pow_pos hr.pos]
  have : NeZero m := ⟨hm_pos.ne'⟩
  have : NeZero (m : Ω) := ⟨Nat.cast_ne_zero.mpr hm_pos.ne'⟩
  rcases IsAlgClosed.exists_root _ (Polynomial.degree_cyclotomic_pos m Ω hm_pos).ne'
    with ⟨ζ, hζ_rt⟩
  have hζ : IsPrimitiveRoot ζ m := (Polynomial.isRoot_cyclotomic_iff (n := m)).mp hζ_rt
  rcases exists_finite_galois_containing ζ with ⟨E, hEfin, hEgal, hζE⟩
  have : FiniteDimensional ℚ E := hEfin
  have : IsGalois ℚ E := hEgal
  have hE_norm : Normal ℚ E := IsGalois.to_normal
  have hτζ : τ ζ = ζ ^ multOf r := Set.mem_iInter.mp hτ_all (⟨r, hr⟩, k) ζ hζ
  have hτ_pow : ∀ n : ℕ, (τ ^ n) ζ = ζ ^ ((multOf r) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, hτζ, ← pow_mul, mul_comm (multOf r),
        ← pow_succ]
  set d := orderOf (AlgEquiv.restrictNormalHom E τ)
  have hfix_d : (τ ^ d) ζ = ζ := by
    have h1 : ∀ n : ℕ, (((AlgEquiv.restrictNormalHom E τ) ^ n) ⟨ζ, hζE⟩).1 = (τ ^ n) ζ := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply]
        exact (AlgEquiv.restrictNormal_commutes τ E _).trans (congrArg τ ih)
    rw [← h1 d, pow_orderOf_eq_one, AlgEquiv.one_apply]
  rw [hτ_pow d] at hfix_d
  have hpow1 : ζ ^ ((multOf r) ^ d) = ζ ^ 1 := by rw [pow_one, hfix_d]
  have hmod1 : (multOf r) ^ d ≡ 1 [MOD m] := by
    have h1 : 1 ≤ (multOf r) ^ d :=
      Nat.one_le_pow d _ (by by_cases h2 : r = 2 <;> simp [multOf, h2])
    have hζ_sub : ζ ^ ((multOf r) ^ d - 1) = 1 := by
      apply mul_right_cancel₀ (hζ.ne_zero hm_pos.ne')
      rw [← pow_succ, Nat.sub_add_cancel h1, one_mul, hfix_d]
    exact ((Nat.modEq_iff_dvd' h1).mpr (hζ.dvd_of_pow_eq_one _ hζ_sub)).symm
  have hd_k' : r ^ k' ∣ d := (lte_cyclotomic_order_dvd hr (Nat.succ_pos k)).2 hmod1
  exact ⟨E, hEfin, hE_norm, dvd_trans (pow_dvd_pow r (Nat.le_succ k)) hd_k'⟩

/-- Positive characteristic-`0` counterpart inside `AlgebraicClosure ℚ`: for every prime `p`, there
exists a countable perfect subfield `L : IntermediateField ℚ (AlgebraicClosure ℚ)` with
`HasZpAbsoluteGaloisGroup p ↥L` that admits an algebraic quasi-finite subfield and realizes the
full maximal procyclic descent spectrum `{S : Set ℕ | (∀ r ∈ S, r.Prime) ∧ p ∈ S}` (and whose ring
automorphism group has at least continuum cardinality). -/
theorem charZero_exists_zp_field_with_quasiFinite_subfield (p : ℕ) [Fact p.Prime] :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
      Countable ↥L ∧
      PerfectField ↥L ∧
      HasZpAbsoluteGaloisGroup p ↥L ∧
      AdmitsAlgebraicQuasiFiniteSubfield ↥L ∧
      (∃ f : (ℕ → Bool) → (↥L ≃+* ↥L), Function.Injective f) ∧
      ProcyclicDescentSpectrum ↥L = {S : Set ℕ | (∀ r ∈ S, r.Prime) ∧ p ∈ S} := by
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := isAlgClosure_algClosureRat
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := isAlgebraic_algClosureRat
  have : IsGalois ℚ (AlgebraicClosure ℚ) := isGalois_algClosureRat
  rcases exists_universal_cyclotomic_aut_rat with ⟨τ, hτ⟩
  rcases exists_zhat_hom_of_element τ with ⟨Ψ, hΨ_cont, _, _, hΨ_inj_of, _⟩
  rcases exists_zp_field_of_zhat_embedding ℚ p Ψ hΨ_cont (hΨ_inj_of hτ) with
    ⟨L, hperf, hzp, hdesc, hspec⟩
  have hcntΩ : Countable (AlgebraicClosure ℚ) :=
    Function.Surjective.countable enumAlgRat_surjective
  have hcntL : Countable ↥L :=
    Function.Injective.countable
      (Subtype.val_injective : Function.Injective (Subtype.val : ↥L → AlgebraicClosure ℚ))
  rcases quasiFiniteDescent_automorphism_obstruction p ↥L hzp hdesc with ⟨_, hcont_aut, _⟩
  exact ⟨L, hcntL, hperf, hzp, hdesc, hcont_aut, hspec⟩

/-- Sharp extremal descent-spectrum dichotomy inside `AlgebraicClosure ℚ`: for every prime `p`,
`AlgebraicClosure ℚ` simultaneously contains perfect algebraic extensions `L_min, L_max` of `ℚ`,
both having absolute Galois group topologically isomorphic to `Multiplicative (PadicInt p)`, such
that `L_min` is automorphism-rigid, contains no quasi-finite subfield, and achieves the unique
minimal procyclic descent spectrum `{{p}}`, while `L_max` has continuum many automorphisms, contains
an algebraic quasi-finite subfield, and achieves the unique maximal procyclic descent spectrum
`{S : Set ℕ | (∀ r ∈ S, r.Prime) ∧ p ∈ S}`. -/
theorem algebraicClosureRat_descent_spectrum_dichotomy (p : ℕ) [Fact p.Prime] :
    ∃ L_min L_max : IntermediateField ℚ (AlgebraicClosure ℚ),
      HasZpAbsoluteGaloisGroup p ↥L_min ∧
      HasZpAbsoluteGaloisGroup p ↥L_max ∧
      IsAutomorphismRigid ↥L_min ∧
      ¬ AdmitsAlgebraicQuasiFiniteSubfield ↥L_min ∧
      ProcyclicDescentSpectrum ↥L_min = {({p} : Set ℕ)} ∧
      ¬ IsAutomorphismRigid ↥L_max ∧
      AdmitsAlgebraicQuasiFiniteSubfield ↥L_max ∧
      ProcyclicDescentSpectrum ↥L_max = {S : Set ℕ | (∀ r ∈ S, r.Prime) ∧ p ∈ S} := by
  let L_min := rigidZpField p (fun _ => false)
  rcases rigidZpField_hasZpAbsoluteGaloisGroup p (fun _ => false) with ⟨hzp_min, _, _⟩
  rcases rigidZpField_no_quasiFinite_subfield_and_spectrum p (fun _ => false) with
    ⟨_, hno_min, hspec_min⟩
  rcases charZero_exists_zp_field_with_quasiFinite_subfield p with
    ⟨L_max, _, _, hzp_max, hdesc_max, _, hspec_max⟩
  rcases quasiFiniteDescent_automorphism_obstruction p ↥L_max hzp_max hdesc_max with
    ⟨_, _, hnot_rig⟩
  exact ⟨L_min, L_max, hzp_min, hzp_max,
    rigidZpField_isAutomorphismRigid p (fun _ => false), hno_min, hspec_min,
    hnot_rig, hdesc_max, hspec_max⟩

end Mathoverflow388593

end
