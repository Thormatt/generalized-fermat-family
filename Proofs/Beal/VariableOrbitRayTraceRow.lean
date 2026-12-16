module

public import Proofs.Beal.VariableOrbitRayPrincipal
public import Proofs.Beal.VariableOrbitGaussDigits
import Mathlib.Tactic

/-! # From the trace divisor to the full weighted row -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTraceRow
open NumberField IsDedekindDomain
open scoped IsMulCommutative
open VariableOrbitRayFourier (residue)
open VariableOrbitRayBlock (extend)
open VariableOrbitRayObstruction (Relations)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {p q n : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "I" => (ZMod p)ˣ
local notation "J" => Fin ((p-1)/n)

/-- Reciprocity on one representative per prime above q. Entries with
multiplicity zero may be included in the support. -/
def Principal (p n : ℕ) (E : Type) [Field E] [NumberField E] : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [Algebra E L] [FiniteDimensional E L]
    [IsAbelianGalois E L] (v : Fin ((p-1)/n) → HeightOneSpectrum (𝓞 E))
    (w : Fin ((p-1)/n) → HeightOneSpectrum (𝓞 L)) (x : 𝓞 E), x ≠ 0 →
    (∀ P' : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 E) P'.asIdeal) →
    Function.Injective v → (∀ d, (w d).asIdeal.LiesOver (v d).asIdeal) →
    (∀ P' : HeightOneSpectrum (𝓞 E), x ∈ P'.asIdeal → P' ∈ Set.range v) →
    ∏ d, (arithFrobAt (S:=𝓞 L) (𝓞 E) Gal(L/E) (w d).asIdeal) ^
      multiplicity (v d).asIdeal (Ideal.span {x})=1

variable (r : Fin ((p-1)/n) → (ZMod p)ˣ) (count : n * Fintype.card (Fin ((p-1)/n)) = p-1)
    (cover : ∀ d : (ZMod p)ˣ, ∃ a k, k<n ∧ (r a:ZMod p)*(q:ZMod p)^k = d)
    (unit : IsUnit (q:ZMod p)) (h : (ZMod p)ˣ → ℕ)
    (orbit : ∀ a k (d : (ZMod p)ˣ), (r a:ZMod p)*(q:ZMod p)^k = d → (h d:ZMod q) = h (r a))

include count cover unit orbit

/-- Expand the contribution from each prime into its n labelled embeddings. -/
theorem expand (b : I) :
    ∑ d : I, residue q (d:P)*(h (b*d):Q) =
    ∑ a : J, ((∑ k ∈ Finset.range n, ((↑(b⁻¹*r a):P)*(q:P)^k).val : ℕ):Q)*(h (r a):Q) := by
  let u : I := unit.unit
  have uq : (u:P)=q := rfl
  let e : J × Fin n → I := fun y => (b⁻¹*r y.1)*u^y.2.val
  have bij : Function.Bijective e := by
    apply (Fintype.bijective_iff_surjective_and_card e).mpr
    refine ⟨?_,by rw [Fintype.card_prod,Fintype.card_fin n,mul_comm,count,ZMod.card_units]⟩
    intro d
    obtain ⟨a,k,lt,eq⟩ := cover (b*d)
    have e' : r a*u^k = b*d := Units.ext (by rw [Units.val_mul,Units.val_pow_eq_pow_val,uq,eq])
    exact ⟨(a,⟨k,lt⟩),show b⁻¹*r a*u^k=d by rw [mul_assoc,e',inv_mul_cancel_left]⟩
  let F := fun d : I => residue q (d:P)*(h (b*d):Q)
  change ∑ d, F d = _
  rw [← Fintype.sum_bijective e bij (fun y => F (e y)) F (fun _ => rfl),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_range,Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have rot := orbit a k.val (r a*u^k.val) (by rw [Units.val_mul,Units.val_pow_eq_pow_val,uq])
  change residue q (↑((b⁻¹*r a)*u^k.val):P)*(h (b*(b⁻¹*r a*u^k.val)):Q) = _
  rw [←mul_assoc b,mul_inv_cancel_left,rot,Units.val_mul,Units.val_pow_eq_pow_val,uq]
  rfl

variable {G : Type*} [CommGroup G] (τ : G) (order : orderOf τ=q) (dv : p ∣ q^n-1)

include order dv

/-- Multiply the digit sum by p to replace it by (q−1) times an orbit sum.
Only the factor q−1 needs to be cancelled modulo q. -/
theorem row (b : I) (principal :
    ∏ a : J, (τ ^ h (r a)) ^ (Nat.digits q
      ((↑(b⁻¹*r a):P).val*((q^n-1)/p))).sum = 1) :
    ∑ d : I, residue q (d:P)*(h (b*d):Q)=0 := by
  rw [expand r count cover unit h orbit b]
  simp only [←pow_mul,Finset.prod_pow_eq_pow_sum] at principal
  have div := orderOf_dvd_of_pow_eq_one principal
  rw [order] at div
  have scaled := dvd_mul_of_dvd_right div p
  have step (a : J) :
      p * (h (r a) * (Nat.digits q ((↑(b⁻¹*r a):P).val*((q^n-1)/p))).sum) =
      (q-1) * (h (r a) * ∑ k ∈ Finset.range n, ((↑(b⁻¹*r a):P)*(q:P)^k).val) := by
    rw [mul_left_comm p,VariableOrbitGaussDigits.formula _ dv,mul_left_comm]
  rw [Finset.mul_sum] at scaled
  simp only [step] at scaled
  rw [← Finset.mul_sum] at scaled
  have result := (hq.out.dvd_mul.mp scaled).resolve_left
    (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hq.out.one_lt) (Nat.sub_lt hq.out.pos one_pos))
  have z := (ZMod.natCast_eq_zero_iff _ q).mpr result
  simpa only [Nat.cast_sum,Nat.cast_mul,mul_comm] using z

theorem relations (principal : ∀ b : I,
    ∏ a : J, (τ ^ h (r a)) ^ (Nat.digits q
      ((↑(b⁻¹*r a):P).val*((q^n-1)/p))).sum = 1) :
    Relations (extend q h) := by
  intro a na
  let b : I := Units.mk0 a na
  rw [←row r count cover unit h orbit τ order dv b (principal b)]
  symm
  apply Fintype.sum_of_injective (fun d : I => (d:P)) Units.val_injective
  · intro d nd
    have dz : d=0 := by
      by_contra nz
      exact nd ⟨Units.mk0 d nz,rfl⟩
    simp [dz,residue]
  intro d
  change _ = residue q (d:P)*extend q h ((b*d:I):P)
  rw [extend,dite_eq_right (b*d).ne_zero]
  rw [show Units.mk0 ((b*d:I):P) (b*d).ne_zero=b*d from Units.ext rfl]

#print axioms Principal
#print axioms expand
#print axioms row
#print axioms relations
end
end Proofs.Beal.VariableOrbitRayTraceRow
