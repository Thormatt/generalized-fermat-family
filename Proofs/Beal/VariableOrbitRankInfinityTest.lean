module

public import Proofs.Beal.VariableOrbitRankInfinityVisible
public import Proofs.Beal.VariableOrbitRayShiftDigit
import Mathlib.Tactic

/-! # A single Witt residue for the infinity branch

Write c for the lifted cross ratio. The relation
`scale c ^ q = -(2 * beta g c)^2 * c * (1-c)` implies that the Witt
logarithmic derivative of `c * (1-c)` is minus twice the Frobenius
of the branch shift. Hence we can test the branch before choosing
a Witt disk and before extending the residue field.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityTest
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 7800

open NumberField VariableWitt VariableAmbient VariableSplitLocal VariableCharacter
open VariableOrbitRankInfinityReduction (Red)
open VariableOrbitRankInfinityWitt (units)
open VariableOrbitRankInfinityPoint (beta scale)
open VariableOrbitRankInfinityDistinct (C)
open VariableOrbitRankInfinityVisible (Bright)
open VariableOrbitRayShiftDigit (D delta spec product power minus two)
open VariableAwayAssembly (embed f)

def Test (q : ℕ) [Fact q.Prime] {K : Type*} [Field K] [Finite K] [CharP K q]
    (o : Bool) (w : K) : Prop :=
  ∃ c : W q K, incl q K c = C o (Z q w) ∧ ρ q K (delta (c*(1-c))) ≠ 0

variable {q : ℕ} [hq : Fact q.Prime] {K : Type*} [Field K] [Finite K] [CharP K q]
    {x d : W q K} (A : Disk q (ρ q K) x d)

local notation "π" => ρ q K
local notation "ι" => incl q K
local notation "σ" => WittVector.map (frobenius K q)

theorem principal (odd : Odd q) (e : W q K) :
    D (1+(q:W q K)*e) = (π e)^q := by
  obtain ⟨z,hz⟩ := VariableCusp.odd_step odd (1:W q K) e (le_refl 1)
  rw [pow_one,one_pow,one_pow,one_mul] at hz
  have de : delta (1+(q:W q K)*e) = σ e - (q:W q K)*(e+(q:W q K)*z) := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.out.ne_zero : (q:W q K)≠0)
    rw [←spec,map_add,map_one,map_mul,map_natCast,hz]
    ring
  simp only [D,de,map_sub,map_mul,map_add,map_one,map_natCast,CharP.cast_eq_zero K q,
    zero_mul,sub_zero,add_zero,one_pow,div_one]
  rfl

omit [Finite K] in
theorem reduction : π A.β ≠ 0 := by
  rw [A.digit,map_mul,map_pow,map_add,map_one,map_mul,map_natCast,CharP.cast_eq_zero K q,
    zero_mul,add_zero,mul_one]
  exact pow_ne_zero _ A.nonzero

theorem digit (odd : Odd q) : D (2*A.β) = (shift q (π A.E))^q := by
  have h2 : π (2:W q K) ≠ 0 := by
    obtain ⟨g,e⟩ := odd
    rw [map_ofNat]
    exact VariableCusp.residue_two_ne e.symm
  have frob : (D (2:W q K))^q = D (2:W q K) := by
    rw [←VariableOrbitRayShiftDigit.frob,map_ofNat]
  have ha : π (1+(q:W q K)*A.E) ≠ 0 := by
    rw [map_add,map_one,map_mul,map_natCast,CharP.cast_eq_zero K q,zero_mul,add_zero]
    exact one_ne_zero
  rw [product h2 (reduction A),A.digit,
    product (by rw [map_pow]; exact pow_ne_zero _ A.nonzero) ha,power A.nonzero,
    CharP.cast_eq_zero K q,zero_mul,zero_add,principal odd,
    show shift q (π A.E)=D (2:W q K)+π A.E by rw [shift,two odd];ring,
    add_pow_char, frob]

variable {g : ℕ} {X : T q K} {X₀ : K}

theorem formula (hg : 2*g+1=q) (r : Red π ι X X₀) (a : X₀ ≠ 0) (b : 1-X₀ ≠ 0)
    (t : 2*X₀-1 ≠ 0) (e : ι A.β = beta g X)
    {c : W q K} (hc : ι c = X) :
    D (c*(1-c)) = -2 * (shift q (π A.E))^q := by
  have odd : Odd q := ⟨g,hg.symm⟩
  have h2 : (2:K)≠0 := VariableCusp.residue_two_ne hg
  have n2 : π (2:W q K)≠0 := by rw [map_ofNat]; exact h2
  have rc : π c=X₀ := by
    obtain ⟨w,ew,rw'⟩ := r
    exact (congrArg π ((incl_injective q K) (hc.trans ew.symm))).trans rw'
  have c0 : π (c*(1-c)) ≠ 0 := by rw [map_mul,map_sub,map_one,rc];exact mul_ne_zero a b
  obtain ⟨z,hz,rz⟩ := VariableOrbitRankInfinityResidue.scale_red units r a b
  have z0 : π z ≠ 0 := by rw [rz]; exact (VariableOrbitRankInfinityPoint.nz h2 a b t g).1
  have eq : z^q = -1*(2*A.β)^2*(c*(1-c)) := by
    have shape := VariableOrbitRankInfinityPoint.shape hg (two_ne_zero (α:=T q K))
      (r.nz units a) ((Red.one.sub r).nz units b) (((Red.two.mul r).sub Red.one).nz units t)
    apply incl_injective q K
    rw [map_pow,hz,map_mul,map_mul,map_neg,map_one,map_pow,map_mul,map_ofNat,e,
      map_mul,hc,map_sub,map_one,hc,shape]
    ring
  have d0 : π (2*A.β) ≠ 0 := by rw [map_mul]; exact mul_ne_zero n2 (reduction A)
  have s0 : π ((2*A.β)^2) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ d0
  have neg : π (-1) ≠ 0 := by rw [map_neg,map_one]; exact neg_ne_zero.mpr one_ne_zero
  have h := congrArg D eq
  rw [power z0,CharP.cast_eq_zero K q,zero_mul,
    product (by rw [map_mul]; exact mul_ne_zero neg s0) c0,
    product neg s0,minus odd,zero_add,power d0,Nat.cast_two,digit A odd] at h
  linear_combination -h

variable {p : ℕ} [hp : Fact p.Prime] {o : Bool} {w : K}

open VariableOrbitRankInfinityDistinct (J L labels)
open VariableOrbitRankInfinityBranch (disk residue)

theorem unit_test (hg : 2*g+1=q)
    (r : Red π ι X X₀) (a : X₀ ≠ 0) (b : 1-X₀ ≠ 0) (t : 2*X₀-1 ≠ 0) :
    (∃ c : W q K, ι c = X ∧ π (delta (c*(1-c))) ≠ 0) ↔ Bright q (beta g X) := by
  have h2 : (2:K) ≠ 0 := VariableCusp.residue_two_ne hg
  constructor
  · rintro ⟨c,hc,ok⟩
    obtain ⟨B,hB,rB⟩ := residue g h2 a b t r
    obtain ⟨y,A,e⟩ := disk (by rw [rB]; exact (VariableOrbitRankInfinityPoint.nz h2 a b t g).2.1)
    have hc0 : π (c*(1-c))≠0 := by
      obtain ⟨u,hu,ru⟩ := r
      rw [map_mul,map_sub,map_one,(incl_injective q K) (hc.trans hu.symm),ru]
      exact mul_ne_zero a b
    refine ⟨_,_,A,(congrArg ι e).trans hB,?_⟩
    intro z
    have same := formula A hg r a b t ((congrArg ι e).trans hB) hc
    rw [z,zero_pow hq.out.ne_zero,mul_zero,D] at same
    exact div_ne_zero ok (pow_ne_zero _ hc0) same
  · rintro ⟨x,d,A,e,z⟩
    obtain ⟨c,hc,_⟩ := id r
    refine ⟨c,hc,?_⟩
    intro bad
    have same := formula A hg r a b t e hc
    rw [D,bad,zero_div] at same
    exact mul_ne_zero (neg_ne_zero.mpr h2) (pow_ne_zero _ z) same.symm

theorem local_test (hw : IsPrimitiveRoot w p) (hg : 2*g+1=q)
    (big : 32<p) (ns : 2*C o w-1 ≠ 0) :
    Test q o w ↔ Bright q (beta g (C o (Z q w))) := by
  have x : Red π ι (Z q w) w := ⟨liftRoot q w,rfl,residue_liftRoot q w⟩
  have j : Red π ι (J o (Z q w)) (J o w) := by cases o;exact x.pow 3;exact x.pow 12
  have l : Red π ι (L o (Z q w)) (L o w) := by cases o;exact x.pow 12;exact x.pow 3
  have p₀ := labels hw big o
  obtain ⟨a,b⟩ := VariableOrbitRankInfinityFour.good rfl p₀.ja p₀.ka p₀.la p₀.jk p₀.jl p₀.lk
  exact unit_test hg (VariableOrbitRankInfinityLift.cr units x j (x.pow 4) l p₀) a b ns

theorem frobenius_test :
    Bright q (beta g (C o (Z q w))) ↔ Bright q (beta g (C o ((Z q w)^q))) := by
  let ϕ := RingEquiv.ofBijective (frobenius K q)
    (Finite.injective_iff_bijective.mp (frobenius K q).injective)
  have e : VariableOrbitWittInclude.ext q ϕ.toRingHom (beta g (C o (Z q w))) =
      beta g (C o ((Z q w)^q)) := by
    rw [VariableOrbitRankInfinitySign.map_beta,VariableOrbitRankInfinitySign.map_C,
      VariableOrbitWittInclude.teich]
    change beta g (C o (Z q (w^q))) = _
    rw [Z,Z,liftRoot_pow,map_pow]
  rw [←e]
  exact ⟨fun h => h.map _,fun h => by
    have out := h.map ϕ.symm.toRingHom
    rwa [VariableOrbitWittInclude.compose q ϕ.toRingHom ϕ.symm.toRingHom
      ϕ.symm_apply_apply] at out⟩

variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] {v : B}
    (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (hw : IsPrimitiveRoot w p)
    {β : E} (model : β = embed E h hv (beta g (C o v)))

include model in
theorem iff_bright (hg : 2*g+1=q) (big : 32<p) (ns : 2*C o w-1 ≠ 0) :
    Test q o w ↔ Bright q (f E h hw β) := by
  rw [VariableOrbitRankInfinityVisible.image E h hv hw model]
  exact (local_test hw hg big ns).trans frobenius_test

#print axioms digit
#print axioms formula
#print axioms unit_test
#print axioms local_test
#print axioms iff_bright

end
end Proofs.Beal.VariableOrbitRankInfinityTest
