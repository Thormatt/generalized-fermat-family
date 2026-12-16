module

public import Proofs.Beal.VariableOrbitWittGal
public import Proofs.Beal.VariableOrbitRayTrace
import Mathlib.Tactic

/-! # Fixed field for a full residue Frobenius traversal -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTraceFixed
open Polynomial VariableWitt VariableAmbient VariableOrbitWittInclude
open VariableOrbitWittGal (map_poly)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable (q : ℕ) [Fact q.Prime]
variable {K M : Type*} [Field K] [Field M] [Finite K] [Finite M] [CharP K q] [CharP M q]
    [Algebra (ZMod q) K] (i : K →+* M)

local notation "σ" => iterateFrobenius M q (Module.finrank (ZMod q) K)

omit [CharP K q] [Finite M] in
theorem residue (x : M) : σ x=x ↔ ∃ a : K, i a=x := by
  let _ := Fintype.ofFinite K
  rw [iterateFrobenius_def,← VariableOrbitRayTrace.size (q:=q),Nat.card_eq_fintype_card]
  constructor
  · intro hx
    have split : (X^(Fintype.card K)-X : K[X]).Splits := by
      rw [splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,Finset.card_val,
        Finset.card_univ,natDegree_X_pow_sub_X Fintype.one_lt_card]
    have root : x ∈ ((X^(Fintype.card K)-X : K[X]).map i).roots := by
      rw [Polynomial.map_sub,Polynomial.map_pow,map_X,mem_roots
        (X_pow_sub_X_ne_zero Fintype.one_lt_card),IsRoot.def,eval_sub,eval_pow,eval_X,hx,sub_self]
    rw [split.roots_map,Multiset.mem_map] at root
    obtain ⟨a,_,e⟩ := root
    exact ⟨a,e⟩
  rintro ⟨a,rfl⟩
  rw [←map_pow,FiniteField.pow_card]

omit [CharP K q] [Finite M] in
theorem integer (x : W q M) : WittVector.map σ x=x ↔ ∃ a : W q K, WittVector.map i a=x := by
  constructor
  · intro e
    have h (n : ℕ) : ∃ a : K, i a = x.coeff n :=
      (residue q i _).mp (congrArg (fun y => y.coeff n) e)
    choose a ha using h
    refine ⟨WittVector.mk q a,?_⟩
    ext n
    exact ha n
  rintro ⟨a,rfl⟩
  ext n
  rw [WittVector.map_coeff]
  exact (residue q i _).mpr ⟨_,WittVector.map_coeff i a n |>.symm⟩

omit [Finite M] in
theorem fixed_frac (x : U q K) : frac q σ (frac q i x)=frac q i x := by
  have h : (frac q σ).comp (frac q i) = frac q i := by
    apply IsFractionRing.ringHom_ext (A:=W q K)
    intro y
    rw [RingHom.comp_apply,frac_algebra,frac_algebra,(integer q i _).mpr ⟨y,rfl⟩]
  exact DFunLike.congr_fun h x

theorem descend_frac (x : U q M) (e : frac q σ x=x) : ∃ y : U q K, frac q i y=x := by
  obtain ⟨n,a,ha⟩ := VariableOrbitWittDescend.clear q x
  have h : WittVector.map σ a = a := by
    apply IsFractionRing.injective (W q M) (U q M)
    rw [←frac_algebra,←ha,map_mul,map_pow,map_natCast,e]
  obtain ⟨b,rfl⟩ := (integer q i a).mp h
  refine ⟨algebraMap _ (U q K) b / (q:U q K)^n,?_⟩
  rw [map_div₀,frac_algebra,map_pow,map_natCast,
    div_eq_iff (pow_ne_zero _ (by exact_mod_cast (NeZero.ne q) : (q:U q M)≠0)),←ha,mul_comm]

theorem poly_descend (p : (U q M)[X]) (e : p.map (frac q σ) = p) :
    ∃ P : (U q K)[X], P.map (frac q i) = p := by
  have h (n : ℕ) : ∃ a : U q K, frac q i a = p.coeff n := by
    apply descend_frac q i
    rw [←coeff_map,e]
  choose a ha using h
  refine ⟨∑ n ∈ Finset.range (p.natDegree+1), C (a n)*X^n,?_⟩
  rw [Polynomial.map_sum]
  simp only [Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,ha]
  exact p.as_sum_range_C_mul_X_pow.symm

theorem fixed (x : T q K) :
    VariableOrbitWittInclude.ext q σ (VariableOrbitWittInclude.ext q i x) =
      VariableOrbitWittInclude.ext q i x := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    rw [map_poly,map_poly,map_map,show (frac q σ).comp (frac q i) = frac q i from
      RingHom.ext (fixed_frac q i)]

theorem descend (z : T q M) (e : VariableOrbitWittInclude.ext q σ z=z) :
    ∃ x : T q K, VariableOrbitWittInclude.ext q i x=z := by
  obtain ⟨p,hp,rfl⟩ := (AdjoinRoot.powerBasis (cyclotomic_ne_zero q (U q M))).exists_eq_aeval z
  rw [AdjoinRoot.powerBasis_dim] at hp
  rw [AdjoinRoot.powerBasis_gen,AdjoinRoot.aeval_eq] at e ⊢
  rw [map_poly] at e
  have eq : p.map (frac q σ) = p := by
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_dvd_of_natDegree_lt (AdjoinRoot.mk_eq_mk.mp e)
    exact natDegree_sub_le _ _ |>.trans_lt (max_lt (natDegree_map_le.trans_lt hp) hp)
  obtain ⟨P,rfl⟩ := poly_descend q i p eq
  exact ⟨AdjoinRoot.mk (phi q K) P,map_poly q i P⟩

#print axioms residue
#print axioms integer
#print axioms fixed
#print axioms descend
end
end Proofs.Beal.VariableOrbitRayTraceFixed
