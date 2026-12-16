module

public import Proofs.Beal.VariableOrbitRayTraceRow
public import Proofs.Beal.VariableOrbitRayExtensionPrimes
public import Proofs.Beal.VariableOrbitGaussNonsplit
import Mathlib.Tactic

/-! # One prime per residue orbit gives all the weighted relations -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTraceArtin
open NumberField IsDedekindDomain VariableAmbient
open scoped IsMulCommutative
open VariableOrbitRayBlock (extend)
open VariableOrbitRayObstruction (Relations)
open VariableOrbitRayResidue (prime red mem)
open VariableOrbitRayTraceRow (Principal)
open VariableOrbitGaussTraceSum (G)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {p q n : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {E : Type} [Field E] [NumberField E] {z x : 𝓞 E}
    {M : Type*} [Field M] [Finite M] [CharP M q] [Algebra (ZMod q) M]
    {w : M} (g : (ZMod p)ˣ → E →+* T q M)
    (hz : IsPrimitiveRoot z p) (hx : IsPrimitiveRoot x q) (hw : IsPrimitiveRoot w p)
    (size : Nat.card M=q^n) (ord : orderOf (q:ZMod p)=n)
    (root : ∀ d, g d (x:E)=ξ q M) (place : ∀ d, red (g d) z=w^(d:ZMod p).val)
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "I" => (ZMod p)ˣ
local notation "J" => Fin ((p-1)/n)

omit hq [Algebra (ZMod q) M] [CharP M q] in
include hw in
theorem divides : p ∣ Nat.card M-1 := by
  let _ := Fintype.ofFinite M
  apply hw.dvd_of_pow_eq_one
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.pow_card_sub_one_eq_one _ (hw.isUnit hp.out.ne_zero).ne_zero

include hz hx hw size root place in
theorem divisor (b : I) :
    ∃ y : 𝓞 E, y≠0 ∧ y ∣ (q:𝓞 E)^n ∧ ∀ d : I,
    multiplicity (prime (g d)).asIdeal (Ideal.span {y}) =
      (Nat.digits q ((↑(b⁻¹*d):P).val*((q^n-1)/p))).sum := by
  have dv := divides hw
  obtain ⟨c,nc,_,res⟩ := VariableOrbitGaussTraceResidue.character hz hw dv b
  have sup := VariableOrbitGaussTraceSupport.support hx nc
  rw [size,Nat.cast_pow] at sup
  refine ⟨G q (fun u => (c u:𝓞 E)) x,ne_zero_of_dvd_ne_zero
    (pow_ne_zero n (Nat.cast_ne_zero.mpr hq.out.ne_zero)) sup,sup,fun d => ?_⟩
  have pos : 0<Nat.card M-1 := by rw [←Nat.card_units]; exact Nat.card_pos
  have t := Nat.div_pos (Nat.le_of_dvd pos dv) hp.out.pos
  have nd : 0<(↑(b⁻¹*d):P).val := ZMod.val_pos.mpr (b⁻¹*d).ne_zero
  specialize res (b⁻¹*d) (red (g d)) (by rw [mul_inv_cancel_left]; exact place d)
  rw [← size]
  exact VariableOrbitGaussNonsplit.multiplicity_eq (g d) (root d) nc res (mul_pos nd t)
    ((Nat.mul_lt_mul_of_pos_right (↑(b⁻¹*d):P).val_lt t).trans_eq (Nat.mul_div_cancel' dv))

omit [Algebra (ZMod q) M] in
include hw size ord place in
/-- Coverage and separation force all embeddings of one orbit to give one prime. -/
theorem same (r : J → I) (sep : ∀ a b k, (r a:P)*(q:P)^k = r b → a=b)
    (cover : ∀ Y : HeightOneSpectrum (𝓞 E), (q:𝓞 E) ∈ Y.asIdeal →
      Y ∈ Set.range (fun a => prime (g (r a))))
    (a : J) (k : ℕ) (d : I) (eq : (r a:P)*(q:P)^k=d) :
    prime (g d) = prime (g (r a)) := by
  obtain ⟨b,hb⟩ := cover (prime (g d)) (by rw [mem,map_natCast,CharP.cast_eq_zero M q])
  obtain ⟨j,_,e⟩ := VariableOrbitRayExtensionPrimes.orbit g id hw size ord place
    (a:=d) (b:=r b) hb.symm
  have ab := sep a b (k+j) (by rw [pow_add,←mul_assoc,eq]; exact e)
  rw [ab]
  exact hb.symm

omit [Algebra (ZMod q) M] in
theorem invariant (L : Type) [Field L] [NumberField L] [Algebra E L]
    [FiniteDimensional E L] [IsAbelianGalois E L]
    (W : I → HeightOneSpectrum (𝓞 L)) (lies : ∀ d, (W d).asIdeal.LiesOver (prime (g d)).asIdeal)
    (τ : Gal(L/E)) (order : orderOf τ=q) (h : I → ℕ)
    (frob : ∀ d, arithFrobAt (S:=𝓞 L) (𝓞 E) Gal(L/E) (W d).asIdeal=τ^(h d))
    {a b : I} (eq : prime (g a) = prime (g b)) :
    (h a:Q) = h b := by
  let _ := lies a
  let _ := lies b
  have under : (W a).asIdeal.under (𝓞 E) = (W b).asIdeal.under (𝓞 E) := by
    rw [← Ideal.over_def (W a).asIdeal (prime (g a)).asIdeal,
      ← Ideal.over_def (W b).asIdeal (prime (g b)).asIdeal,eq]
  have conj := isConj_arithFrobAt (𝓞 E) Gal(L/E) (W a).asIdeal (W b).asIdeal under
  rw [isConj_iff_eq,frob,frob,(isOfFinOrder_of_finite τ).pow_eq_pow_iff_modEq,order] at conj
  exact (ZMod.natCast_eq_natCast_iff _ _ q).mpr conj

include hz hx hw size ord root place in
theorem artin (dim : Module.finrank ℤ (𝓞 E)=(p-1)*(q-1))
    (recip : Principal p n E) (L : Type) [Field L] [NumberField L]
    [Algebra E L] [FiniteDimensional E L] [IsAbelianGalois E L]
    (W : I → HeightOneSpectrum (𝓞 L)) (lies : ∀ d, (W d).asIdeal.LiesOver (prime (g d)).asIdeal)
    (unram : ∀ Z : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 E) Z.asIdeal)
    (τ : Gal(L/E)) (order : orderOf τ=q) (h : I → ℕ)
    (frob : ∀ d, arithFrobAt (S:=𝓞 L) (𝓞 E) Gal(L/E) (W d).asIdeal=τ^(h d)) :
    Relations (extend q h) := by
  have pos : 0<n := Nat.pos_of_ne_zero fun e => by
    have u : 0<Nat.card M-1 := by rw [←Nat.card_units]; exact Nat.card_pos
    rw [size,e,pow_zero,Nat.sub_self] at u
    exact (lt_irrefl _ u)
  obtain ⟨r,count,sep,labels⟩ := VariableOrbitRayExtensionPrimes.representatives pos ord
  obtain ⟨inj,cover⟩ := VariableOrbitRayExtensionPrimes.cover (fun a => g (r a)) r hw size ord
    (fun a => place (r a)) count sep dim hx (fun a => root (r a))
  have unit : IsUnit (q:P) := (orderOf_pos_iff.mp (ord.symm ▸ pos)).isUnit
  have dv : p ∣ q^n-1 := by rw [←size]; exact divides hw
  apply VariableOrbitRayTraceRow.relations r count labels unit h _ τ order dv
  · intro b
    obtain ⟨y,ny,sup,mult⟩ := divisor g hz hx hw size root place b
    have hit : ∀ Y : HeightOneSpectrum (𝓞 E), y ∈ Y.asIdeal →
        Y ∈ Set.range (fun a => prime (g (r a))) := by
      intro Y hy
      exact cover Y (Y.isPrime.mem_of_pow_mem n (Y.asIdeal.mem_of_dvd sup hy))
    have rel := recip L (fun a => prime (g (r a))) (fun a => W (r a)) y ny unram
      inj (fun a => lies (r a)) hit
    simpa only [frob,mult] using rel
  · intro a k d eq
    exact invariant g L W lies τ order h frob (same g hw size ord place r sep cover a k d eq)

#print axioms divisor
#print axioms same
#print axioms invariant
#print axioms artin
end
end Proofs.Beal.VariableOrbitRayTraceArtin
