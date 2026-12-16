module

public import Proofs.Beal.VariableOrbitRayParameter
public import Proofs.Beal.VariableOrbitRayHigher
public import Proofs.Beal.VariableOrbitRaySevenBranch
public import Proofs.Beal.VariableSplitWittDisk
import Mathlib.Tactic

/-! # Witt disk displacement over a general finite residue field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayWildWitt
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableWitt VariableAmbient VariableDescent VariableLocalization
open VariableRealFactor VariableSubstitution VariableCusp VariableCover VariableCharacter
open VariableAwayAssembly (f real real_compat embed f_embed integers)
open VariableAwayJointDisk (curve beta beta_square scalar)
open VariableSplitWitt (disk TestAt origin)
open VariableSplitWittDisk
set_option maxHeartbeats 2800000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {K : Type*} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
  [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (br : Branch)
    (odd : Odd q) (hw : IsPrimitiveRoot w p)


variable [Fact (Odd q)] {a b : ℤ} {P P₀ : Option (F B × F B)}

theorem division {M : Type*} [Field M] [Finite M] [CharP M q]
    {i : K →+* M} (solves : VariableSplitSamples.Solves q i)
    [IsDedekindDomain (Cover q (curve E h hv br))]
    [IsDedekindDomain (Cover q (localCurve p q br (i w)))]
    (global : Global hv q a b br P P₀) :
    let hi := hw.map_of_injective i.injective
    let D := globalPointClass (real E h hv) (global.onCurve odd).1 /
      globalPointClass (real E h hv) (global.onCurve odd).2
    ∃ (u : ClassGroup (Cover q (localCurve p q br (i w)))) (b' : M),
      classMap q (baseMap E h hi) (curve_map E h hv br odd hi) D = u^(q^(br.depth q a b) : ℕ) ∧
      Reads q (ρ q M) (incl q M) (χ h br odd hi u) b' ∧
      b'^(Nat.card K)-b' = -(2*shift q (ρ q M (disk h br odd hi).E)) *
        i (algebraMap (ZMod q) K (VariableOrbitRayCommon.scalar p q br a b *
          Algebra.trace (ZMod q) K (VariableOrbitRaySevenBranch.target h br odd hw))) := by
  intro hi D
  have two := hq.out.two_le
  have hg : 2*(q/2)+1=q := by obtain ⟨g,hg⟩ := odd; omega
  have pos : 0 < q/2 := by omega
  let A := disk h br odd hi
  have hd := A.origin_dvd odd
  obtain ⟨S,hs,hr⟩ := exists_branch_root hg A.kernel hd
  have hc := curve_map E h hv br odd hi
  obtain ⟨t,t₀,r,pair⟩ := VariableOrbitRayParameter.common global hg pos h.ne A.onto A.kernel
    (localReal E h hv hi) (incl_injective q M)
    ((baseMap E h hi).comp (real E h hv)) (integral E h hv hi) hd hc hs hr
  let u₀ := VariableOrbitRayCommon.scalar p q br a b
  let a' := algebraMap (ZMod q) K u₀
  have ha' : i a'=(ZMod.castHom (dvd_refl q) M) u₀ :=
    DFunLike.congr_fun (RingHom.ext_zmod (i.comp (algebraMap (ZMod q) K)) _) u₀
  have hγ : ρ q M A.γ = i (ρ q K (disk h br odd hw).γ) := by
    change ρ q M (VariableWittDisk.gamma p q br (i w)) =
      ρ q M (WittVector.map i (VariableWittDisk.gamma p q br w))
    rw [VariableSplitWitt.map_gamma br odd hw]
  have hE : ρ q M A.E = i (ρ q K (disk h br odd hw).E) :=
    (VariableSplitWitt.map_residue h br odd hw i).symm
  let v' := br.target (q/2) (2-(w^q+(w^q)⁻¹)) (ρ q K (origin p q br w))
  have mom (j : ℕ) (hj : j < q/2) : ρ q M r * ρ q M t₀^(2*j) = i (a' * v' j) := by
    dsimp only [v']
    rw [pair.moments j hj,VariableSplitWittDisk.delta_residue,map_mul,ha',VariableSplitWitt.target,
      VariableSplitWitt.map_origin br odd hw,map_sub,map_ofNat,map_add,map_inv₀,map_pow]
  obtain ⟨u,b',eq,read,out⟩ := VariableOrbitRayHigher.division A hg pos (incl_injective q M) hs hr pair.positive
    pair.difference solves hγ hE mom
  refine ⟨u,b',?_,read,?_⟩
  · dsimp only [D]
    rw [map_div,globalPointClass_map _ _ (incl_injective q M) hc hs _ pair.point,
      globalPointClass_map _ _ (incl_injective q M) hc hs _ pair.point₀,eq]
  · change b'^(Nat.card K)-b' = -2*shift q (i (ρ q K (disk h br odd hw).E)) *
      i (algebraMap (ZMod q) K (Algebra.trace (ZMod q) K
        (algebraMap (ZMod q) K u₀ * VariableOrbitRaySevenBranch.target h br odd hw))) at out
    rw [←Algebra.smul_def,map_smul,smul_eq_mul,neg_mul] at out
    rw [←VariableSplitWitt.map_residue h br odd hw i]
    exact out

#print axioms division
end
end Proofs.Beal.VariableOrbitRayWildWitt
