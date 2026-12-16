module

public import Proofs.Beal.VariableSplitWitt
public import Proofs.Beal.VariableSplitTwo
import Mathlib.Tactic

/-! # Computing the Witt branch shift by a logarithmic derivative

The derivative on units is the reduction of (σ x − x^q)/(q x^q).
Its value on 2 is minus the odd harmonic sum in the branch shift.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayShiftDigit
open VariableWitt VariableCharacter VariableCusp VariableSplitWitt
noncomputable section
set_option maxHeartbeats 1150000
set_option maxRecDepth 5300

variable {q : ℕ} [hq : Fact q.Prime] {K : Type*} [Field K] [CharP K q] [Finite K]
local notation "σ" => WittVector.map (frobenius K q)
local notation "π" => ρ q K

theorem exists_delta (x : W q K) : ∃ y : W q K, σ x - x^q = q*y := by
  apply (kernel q K _).mp
  rw [map_sub,map_pow]
  exact sub_self _

def delta (x : W q K) := (exists_delta x).choose

theorem spec (x : W q K) : σ x - x^q = q*delta x := (exists_delta x).choose_spec

def D (x : W q K) : K := π (delta x) / (π x)^q

theorem delta_mul (x y : W q K) :
    delta (x*y) = σ x * delta y + delta x * y^q := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.out.ne_zero : (q:W q K)≠0)
  rw [←spec,map_mul,mul_pow]
  linear_combination σ x * spec y + y^q * spec x

theorem product {x y : W q K} (hx : π x≠0) (hy : π y≠0) :
    D (x*y) = D x + D y := by
  simp only [D,delta_mul,map_add,map_mul,mul_pow]
  rw [show π (σ x) = π x^q from rfl]
  field_simp
  rw [map_pow,add_comm]

theorem plain {x : W q K} (e : σ x=x^q) : D x=0 := by
  have h := spec x
  rw [e,sub_self,eq_comm] at h
  rw [D,(mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hq.out.ne_zero),
    map_zero,zero_div]

theorem power {x : W q K} (hx : π x≠0) (n : ℕ) : D (x^n) = (n:K)*D x := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul]
    exact plain (by rw [map_one,one_pow])
  | succ n ih =>
    rw [pow_succ,product (by rw [map_pow];exact pow_ne_zero _ hx) hx,ih,Nat.cast_succ,add_mul,one_mul]

theorem root (q : ℕ) [Fact q.Prime] [CharP K q] (w : K) : D (liftRoot q w) = 0 := by
  apply plain
  rw [←liftRoot_pow,liftRoot,liftRoot,WittVector.map_teichmuller]
  rfl

theorem minus (odd : Odd q) : D (-1:W q K) = 0 := by
  apply plain
  rw [map_neg,map_one,odd.neg_one_pow]

theorem frob (x : W q K) : D (σ x) = D x ^ q := by
  have e : delta (σ x) = σ (delta x) := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.out.ne_zero : (q:W q K)≠0)
    rw [←spec,←map_natCast σ q,←map_mul,←spec,map_sub,map_pow]
  rw [D,D,e,div_pow]
  rfl

theorem iterate (x : W q K) (n : ℕ) :
    D (WittVector.map (iterateFrobenius K q n) x) = D x ^ (q^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_one,show iterateFrobenius K q 0=RingHom.id K by ext; simp,
      WittVector.map_id]
    rfl
  | succ n ih =>
    have e : iterateFrobenius K q (n+1) =
        (frobenius K q).comp (iterateFrobenius K q n) := by
      ext y
      rw [iterateFrobenius_def,pow_succ,pow_mul,RingHom.comp_apply,
        frobenius_def,iterateFrobenius_def]
    rw [e]
    change D (σ (WittVector.map (iterateFrobenius K q n) x))=_
    rw [frob,ih,pow_succ,pow_mul]

theorem nat (n : ℕ) : D (n:W q K)^q=D (n:W q K) := by rw [←frob,map_natCast]

theorem two (odd : Odd q) : D (2:W q K) =
    -(∑ j ∈ Finset.range (q/2), (↑(2*j+1):K)⁻¹) := by
  have hg : 2*(q/2)+1=q := by obtain ⟨n,e⟩ := odd;omega
  obtain ⟨a,e,s⟩ := VariableSplitTwo.lift π hg
  have h : (2:W q K)^q = 2*(1+q*a) := by
    rw [←e,←pow_succ',Nat.sub_add_cancel hq.out.one_le]
  have d : delta (2:W q K) = -2*a := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.out.ne_zero : (q:W q K)≠0)
    rw [←spec,map_ofNat,h]
    ring
  rw [D,d,map_mul,map_neg,map_ofNat,s,←frobenius_def,map_ofNat]
  exact (div_eq_iff (residue_two_ne hg)).mpr (by ring)

variable {p : ℕ} [Fact p.Prime] {w : K} (h : VariableAwayFields.Range p q)
    (br : Branch) (odd : Odd q) (hw : IsPrimitiveRoot w p)

theorem gamma :
    D (disk h br odd hw).γ = π (disk h br odd hw).E := by
  let d := disk h br odd hw
  have e : σ d.γ=d.β := map_gamma br odd hw (frobenius K q)
  have c : delta d.γ=d.γ^q*d.E := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.out.ne_zero : (q:W q K)≠0)
    rw [←spec,e,d.digit]
    ring
  change D d.γ=π d.E
  rw [D,c,map_mul,map_pow,mul_div_cancel_left₀ _ (pow_ne_zero _ d.nonzero)]

theorem shift_eq :
    shift q (π (disk h br odd hw).E) = D (2:W q K) + D (disk h br odd hw).γ := by
  rw [two odd,gamma,shift,sub_eq_add_neg,add_comm]

#print axioms product
#print axioms iterate
#print axioms two
#print axioms shift_eq
end
end Proofs.Beal.VariableOrbitRayShiftDigit
