module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.NumberTheory.Padics.ProperSpace

@[expose] public section

set_option maxSynthPendingDepth 3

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
  sorry

/-- Prime-divisibility obstruction: whenever a prime `q` lies in `S₂ \ S₁`, the abstract groups
`Multiplicative (ProcyclicProduct S₁)` and `Multiplicative (ProcyclicProduct S₂)` are not
isomorphic (even without any continuity assumption). -/
theorem not_nonempty_procyclicProduct_mulEquiv {S₁ S₂ : Set ℕ} {q : ℕ} (hq : q.Prime)
    (hq₁ : q ∉ S₁) (hq₂ : q ∈ S₂) :
    IsEmpty (Multiplicative (ProcyclicProduct S₁) ≃* Multiplicative (ProcyclicProduct S₂)) := by
  sorry

/-- For every prime `p`, the multiplicative groups of `ℤ_[p]` and `ZHat` are not isomorphic even
as abstract groups. -/
theorem not_nonempty_zp_mulEquiv_zhat (p : ℕ) [hp : Fact p.Prime] :
    IsEmpty (Multiplicative (PadicInt p) ≃* Multiplicative ZHat) := by
  sorry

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
  sorry

/-- Necessary and sufficient Galois-descent criterion for MathOverflow 388593: a perfect field `L`
whose absolute Galois group is topologically isomorphic to `Multiplicative ℤ_[p]` admits a
quasi-finite subfield `K` over which `L` is algebraic if and only if `L` admits a central
prime-to-`p` complement descent (that is, `L` is Galois over a perfect subfield `K₀` with
`Gal(L/K₀) ≃ₜ* Multiplicative (PrimeComplement p)` and `Gal(AlgebraicClosure L / L)` central in
`Gal(AlgebraicClosure L / K₀)`). -/
theorem admitsAlgebraicQuasiFiniteSubfield_iff (p : ℕ) [hp : Fact p.Prime]
    (L : Type) [Field L] [PerfectField L] (hL : HasZpAbsoluteGaloisGroup p L) :
    AdmitsAlgebraicQuasiFiniteSubfield L ↔ AdmitsCentralPrimeComplementDescent p L := by
  sorry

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
  sorry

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
  sorry

/-- Elementary Schur-Taylor prime-selection theorem: for every polynomial `P : Polynomial ℤ` of
positive degree with nonzero constant term that is separable over `ℚ`, and every nonzero `M : ℕ`,
there exist a prime `ℓ` and an integer `m₀` such that `¬ ℓ ∣ M`, `(ℓ : ℤ) ∣ P.eval m₀`, and
`¬ (ℓ : ℤ) ^ 2 ∣ P.eval m₀`. -/
theorem schur_taylor_exists_prime_val_one (P : Polynomial ℤ) (hdeg : 1 ≤ P.natDegree)
    (hP0 : P.eval 0 ≠ 0) (hsep : (P.map (Int.castRingHom ℚ)).Separable) {M : ℕ} (hM : M ≠ 0) :
    ∃ (ℓ : ℕ) (m₀ : ℤ), ℓ.Prime ∧ ¬ ℓ ∣ M ∧ (ℓ : ℤ) ∣ P.eval m₀ ∧
      ¬ (ℓ : ℤ) ^ 2 ∣ P.eval m₀ := by
  sorry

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
  sorry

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
  sorry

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
            (H ε₁).map (MulAut.conj τ).toMonoidHom ≠ H ε₂ } := by
  sorry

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
    IsSelfCentralizingSubgroup (selfNormalizingZpSubgroup p ε) := by
  sorry

/-- Distinct branch sequences `ε₁ ≠ ε₂` produce non-conjugate self-normalizing `ℤ_[p]`-subgroups
of `AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ`. -/
theorem selfNormalizingZpSubgroup_not_conj (p : ℕ) [Fact p.Prime] {ε₁ ε₂ : ℕ → Bool}
    (hne : ε₁ ≠ ε₂) (τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    (selfNormalizingZpSubgroup p ε₁).map (MulAut.conj τ).toMonoidHom ≠
      selfNormalizingZpSubgroup p ε₂ := by
  sorry

/-- Every `rigidZpField p ε` is a countable perfect field of characteristic `0` whose absolute
Galois group is topologically isomorphic to `Multiplicative (PadicInt p)`. -/
theorem rigidZpField_hasZpAbsoluteGaloisGroup (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) :
    HasZpAbsoluteGaloisGroup p ↥(rigidZpField p ε) ∧
    Countable ↥(rigidZpField p ε) ∧
    PerfectField ↥(rigidZpField p ε) := by
  sorry

/-- Every `rigidZpField p ε` is automorphism-rigid: `Aut(rigidZpField p ε) = {1}`. -/
theorem rigidZpField_isAutomorphismRigid (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) :
    IsAutomorphismRigid ↥(rigidZpField p ε) := by
  sorry

/-- Distinct branch sequences `ε₁ ≠ ε₂` produce non-isomorphic fields `rigidZpField p ε₁` and
`rigidZpField p ε₂` (yielding a continuum `(ℕ → Bool)` of pairwise non-isomorphic counterexamples
for every prime `p`). -/
theorem rigidZpField_nonisomorphic_continuum (p : ℕ) [Fact p.Prime] {ε₁ ε₂ : ℕ → Bool}
    (hne : ε₁ ≠ ε₂) :
    IsEmpty (↥(rigidZpField p ε₁) ≃+* ↥(rigidZpField p ε₂)) := by
  sorry

/-- Strong maximal-subfield rigidity of `rigidZpField p ε`: `L = rigidZpField p ε` has no proper
subfield `K` with `IsGalois ↥K ↥L`, and no proper subfield `K` whose absolute Galois group
`Field.absoluteGaloisGroup ↥K` is abelian. -/
theorem rigidZpField_no_proper_galois_or_abelian_subfield (p : ℕ) [Fact p.Prime]
    (ε : ℕ → Bool) :
    (∀ K : Subfield ↥(rigidZpField p ε), IsGalois ↥K ↥(rigidZpField p ε) → K = ⊤) ∧
    (∀ K : Subfield ↥(rigidZpField p ε),
      (∀ σ τ : Field.absoluteGaloisGroup ↥K, σ * τ = τ * σ) → K = ⊤) := by
  sorry

/-- Every `rigidZpField p ε` contains no quasi-finite subfield at all (even without assuming
algebraicity of the extension), fails `AdmitsAlgebraicQuasiFiniteSubfield`, and has singleton
procyclic descent spectrum `{{p}}`. -/
theorem rigidZpField_no_quasiFinite_subfield_and_spectrum (p : ℕ) [hp : Fact p.Prime]
    (ε : ℕ → Bool) :
    (¬ ∃ K : Subfield ↥(rigidZpField p ε), IsQuasiFiniteField ↥K) ∧
    ¬ AdmitsAlgebraicQuasiFiniteSubfield ↥(rigidZpField p ε) ∧
    ProcyclicDescentSpectrum ↥(rigidZpField p ε) = {({p} : Set ℕ)} := by
  sorry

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
  sorry

/-- Complete refutation of the universal claim in MathOverflow question 388593. -/
theorem not_every_zp_field_has_quasiFinite_subfield :
    ¬ (∀ (L : Type) [Field L] [PerfectField L] (p : ℕ) [Fact p.Prime],
      Nonempty (Field.absoluteGaloisGroup L ≃ₜ* Multiplicative (PadicInt p)) →
        ∃ K : Subfield L,
          Algebra.IsAlgebraic (↥K) L ∧
            IsQuasiFiniteField K) := by
  sorry

/-- Every prime finite field `ZMod q` is quasi-finite: its absolute Galois group is topologically
isomorphic to `Multiplicative ZHat`. -/
theorem finiteField_isQuasiFiniteField (q : ℕ) [hq : Fact q.Prime] :
    IsQuasiFiniteField (ZMod q) := by
  sorry

/-- Universal positive answer inside `AlgebraicClosure (ZMod q)`: for every prime `q`, every
algebraic extension `L` of `ZMod q` is perfect and contains an algebraic quasi-finite subfield
(namely its prime subfield, isomorphic to `ZMod q`). -/
theorem finiteFieldClosure_universal_quasiFinite_descent (q : ℕ) [Fact q.Prime]
    (L : IntermediateField (ZMod q) (AlgebraicClosure (ZMod q))) :
    PerfectField ↥L ∧ AdmitsAlgebraicQuasiFiniteSubfield ↥L := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end Mathoverflow388593

end
