module

public import Proofs.Beal.VariableOrbitRankMultiplier
import Mathlib.Tactic

/-! # Comparing two radical lines in a common ambient field

Equal prime multipliers imply that each Frobenius fixes a quotient root.
The ambient field may ramify, even above the prime being considered.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankRatio
noncomputable section
open NumberField IsDedekindDomain Polynomial VariableCover
open VariableOrbitMotionSign (rad)
open VariableExclusion (powerClass)
open VariableOrbitRayOneRadical (root root_pow)
open VariableOrbitRankMultiplier (Pairs)
open scoped IsMulCommutative
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

variable {q : ℕ} [hq : Fact q.Prime] {E : Type} [Field E] [NumberField E]
    {x y : Eˣ} {ξ : E}
local notation "PE" => HeightOneSpectrum (𝓞 E)

theorem ambient (q : ℕ) [Fact q.Prime] (x y : Eˣ) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra E F)
      (_ : FiniteDimensional E F) (_ : IsGalois E F) (a b : F),
      a^q = algebraMap E F (x:E) ∧ b^q = algebraMap E F (y:E) := by
  let P := rad q x * rad q y
  let F := P.SplittingField
  let _ : NumberField F := NumberField.of_module_finite E F
  let _ : IsGalois E F := { to_normal := Normal.of_isSplittingField P }
  have nz : P ≠ 0 := mul_ne_zero (X_pow_sub_C_ne_zero (NeZero.pos q) _)
    (X_pow_sub_C_ne_zero (NeZero.pos q) _)
  have obtainRoot (v : Eˣ) (dv : rad q v ∣ P) : ∃ a : F, a^q=algebraMap E F (v:E) := by
    have sp := (SplittingField.splits P).of_dvd
      (Polynomial.map_ne_zero nz) (Polynomial.map_dvd _ dv)
    rw [rad,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C] at sp
    obtain ⟨a,e⟩ := sp.exists_eval_eq_zero
      (degree_ne_of_natDegree_ne (by rw [natDegree_X_pow_sub_C]; exact NeZero.ne q))
    rw [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] at e
    exact ⟨a,e⟩
  obtain ⟨a,ha⟩ := obtainRoot x (dvd_mul_right ..)
  obtain ⟨b,hb⟩ := obtainRoot y (dvd_mul_left ..)
  exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,a,b,ha,hb⟩

variable {χ : ClassGroup (𝓞 E) →* rootsOfUnity q E} (hx : Pairs q x χ) (hy : Pairs q y χ)

section
variable {F : Type} [Field F] [NumberField F] [Algebra E F] [FiniteDimensional E F]
    [IsGalois E F] {a b : F}

omit hq in
include hx hy in
theorem fixed {P : PE} {Q : HeightOneSpectrum (𝓞 F)} (lies : Q.asIdeal.LiesOver P.asIdeal)
    (ha : a^q=algebraMap E F (x:E)) (hb : b^q=algebraMap E F (y:E)) :
    arithFrobAt (S:=𝓞 F) (𝓞 E) Gal(F/E) Q.asIdeal (a/b) = a/b := by
  rw [map_div₀,hx P Q lies a ha,hy P Q lies b hb,mul_div_mul_left]
  exact (map_ne_zero (algebraMap E F)).mpr (Units.ne_zero _)

end

omit [NumberField E] in
theorem identity {L : Type} [Field L] [Algebra E L] [IsSplittingField E L (rad q x)]
    (hz : IsPrimitiveRoot ξ q) (live : powerClass q x ≠ 1) (τ : Gal(L/E))
    (fix : τ (root q x L) = root q x L) : τ = 1 := by
  ext z
  change τ z=z
  have hz' : z ∈ Algebra.adjoin E {root q x L} := by
    rw [VariableOrbitRayOneRadical.adjoin L hz live]
    exact Algebra.mem_top
  induction hz' using Algebra.adjoin_induction with
  | algebraMap c => exact τ.commutes c
  | mem b hb => exact (Set.mem_singleton_iff.mp hb).symm ▸ fix
  | add b c _ _ h k => rw [map_add,h,k]
  | mul b c _ _ h k => rw [map_mul,h,k]

variable {L : Type} [Field L] [NumberField L] [Algebra E L] [FiniteDimensional E L]
    [IsAbelianGalois E L] [IsSplittingField E L (rad q (x/y))]

include hx hy in
theorem frobenius (hz : IsPrimitiveRoot ξ q) (live : powerClass q (x/y) ≠ 1)
    (ur : ∀ P : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 E) P.asIdeal)
    {P : PE} {W : HeightOneSpectrum (𝓞 L)} (hw : W.asIdeal.LiesOver P.asIdeal) :
    arithFrobAt (S:=𝓞 L) (𝓞 E) Gal(L/E) W.asIdeal = 1 := by
  obtain ⟨F,fl,nf,al,fd,ga,a,b,ha,hb⟩ := ambient q x y
  obtain ⟨⟨Q,hQ,overQ⟩⟩ := P.asIdeal.nonempty_primesOver (S:=𝓞 F)
  let V : HeightOneSpectrum (𝓞 F) := ⟨Q,hQ,Ideal.ne_bot_of_liesOver_of_ne_bot P.ne_bot Q⟩
  have hv : V.asIdeal.LiesOver P.asIdeal := overQ
  have pow : (a/b)^q = algebraMap E F ((x/y:Eˣ):E) := by
    rw [div_pow,ha,hb,Units.val_div_eq_div_val,map_div₀]
  obtain ⟨j,ej⟩ := VariableOrbitRankMultiplier.embed hz live L pow
  apply identity hz live
  apply j.injective
  change j (arithFrobAt (S:=𝓞 L) (𝓞 E) Gal(L/E) W.asIdeal (root q (x/y) L)) = j (root q (x/y) L)
  rw [←VariableOrbitRankFrob.abelian j V _ ur hv hw,ej]
  exact fixed hx hy hv ha hb

#print axioms ambient
#print axioms fixed
#print axioms identity
#print axioms frobenius

end
end Proofs.Beal.VariableOrbitRankRatio
