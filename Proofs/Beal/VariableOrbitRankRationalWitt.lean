module

public import Proofs.Beal.VariableOrbitRankRationalTower
public import Proofs.Beal.VariableOrbitRankDifference
public import Proofs.Beal.VariableOrbitProjectWittTower
import Mathlib.Tactic

/-! # The rational diagonal reading at all Witt embeddings

The same nonzero scalar works for every conjugate of the global
point and every place. At place 1 the input to the Frobenius
difference is exactly the tangent indexed by the conjugate. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankRationalWitt
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 8500

open VariableAmbient VariableWitt VariableIntegral VariableOrbitProjectOrder
  VariableOrbitProjectComplete VariableOrbitProjectResidue VariableCover
open VariableOrbitProjectSimple (scale scale_ne)
open VariableOrbitProjectIntegralPoint (normalized)
open VariableOrbitRankLeading (Reads)
open VariableOrbitRankDifference (gap)
open VariableOrbitRankRational (value)
open VariableOrbitRayOrbitSum (phase)
open VariableAwayFields (Range z)
open VariableOrbitRayTraceBranch (small)
open VariableSplitThirdChain (D)
open VariableLocalization (classMap)

variable (q : ℕ) [hq : Fact q.Prime] (K : Type*) [Field K] [Finite K] [CharP K q]
local notation "O" => order q K
local notation "L" => T q K
local notation "ι" => algebraMap O L
local notation "r₀" => red q K
local notation "π" => 1-xiOrder q K
local notation "Φ" => VariableOrbitWittInclude.ext q (frobenius K q)

def coeff (d S : ℤ) : K :=
  -4 * r₀ (scale (xiOrder q K) (q/2)) * ((d:K)/S)

theorem nonzero {d S : ℤ} (large : 7≤q) (nd : ¬ (q:ℤ) ∣ d) (ns : ¬ (q:ℤ) ∣ S) :
    coeff q K d S≠0 := by
  have four : (4:K)≠0 := by
    exact_mod_cast mt (CharP.cast_eq_zero_iff K q 4).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hd : (d:K)≠0 := mt (CharP.intCast_eq_zero_iff K q d).mp nd
  have hs : (S:K)≠0 := mt (CharP.intCast_eq_zero_iff K q S).mp ns
  obtain ⟨g,hg⟩ := hq.out.odd_of_ne_two (by omega)
  subst q
  rw [coeff,show (2*g+1)/2=g by omega]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr four) (scale_ne (red_xi _ K))) (div_ne_zero hd hs)

variable {q K} [ho : Fact (Odd q)] [Algebra (ZMod q) K] {d S N : ℤ} {m : ℕ}
    (large : 7≤q) (hm : 2≤m)

include large hm in
theorem tower {β δ : T q K} [IsDedekindDomain (Cover q δ)] (hβ : β^2=δ) (ne : β≠0)
    (hd : Φ δ=δ) (fix : Φ β=β)
    {v y : O} (yv : y=(q:O)^m*v) {x : L} (point : x^q=(β*ι y)^2-δ)
    {a : K} (ev : r₀ v=(d:K)/S*a) :
    ∃ U R : ClassGroup (Cover q δ), U^(q^(m-1):ℕ)=pointIdealClass x (β*ι y) point/R ∧
      R^2=1 ∧ Reads q r₀ π (VariableSplitSigned.signedCharacter q hβ ne
        (D (classMap q Φ hd) (U^2))) (gap q (coeff q K d S) a) := by
  obtain ⟨g,eq⟩ := ho.out
  subst q
  obtain ⟨U,R,h,e,r⟩ := VariableOrbitRankRationalTower.tower
    (surj (2*g+1) K) (ker (2*g+1) K) (primitive (2*g+1) K) hβ ne
    (VariableOrbitProjectWittFrob.fix (2*g+1) K) (VariableOrbitProjectWittFrob.residue (2*g+1) K)
    (fun z => (VariableOrbitProjectWittFrob.compat (2*g+1) K z).symm) hd fix
    (by omega) hm yv point
  have fixed : ((d:K)/S)^(2*g+1)=(d:K)/S := by
    change frobenius K (2*g+1) ((d:K)/S) = _
    rw [map_div₀,map_intCast,map_intCast]
  refine ⟨U,R,h,e,?_⟩
  rw [ev,mul_pow,fixed,←mul_sub,←mul_assoc] at r
  rw [coeff,show (2*g+1)/2=g by omega]
  exact r

section Global
variable {p : ℕ} [hp : Fact p.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q) {w : K} (hw : IsPrimitiveRoot w p) (ns : ¬ (q:ℤ) ∣ S)
    (eq : N=(q:ℤ)^m*d)
    {i : ZMod p} (hi : i≠0)
local notation "sm" => small E h hw
local notation "zᵢ" => phase (z E h) i

omit ho [Algebra (ZMod q) K] in
include ns eq hi in
theorem at_place (t : (ZMod p)ˣ) :
    ∃ v y : O, y=(q:O)^m*v ∧ sm t (normalized E zᵢ N S)=ι y ∧
      r₀ v=(d:K)/S*value w ((t:ZMod p)*i) := by
  let u : O := zOrder q (phase w (t:ZMod p)) ^ i.val
  have residue : r₀ u = phase w ((t:ZMod p)*i) := by
    rw [VariableOrbitRayOrbitSum.mul hw.pow_eq_one]
    exact (map_pow r₀ _ _).trans (congrArg (· ^ i.val) (red_z q _))
  have lift : ι u = sm t zᵢ := by
    dsimp only [u,phase]
    rw [map_pow,map_pow]
    exact congrArg (· ^ i.val)
      (VariableAwayAssembly.f_z E h (VariableOrbitRayOrbitSum.primitive hw t.ne_zero)).symm
  have ds : (S:K)≠0 := mt (CharP.intCast_eq_zero_iff K q S).mp ns
  have add := VariableOrbitProjectWittDigit.plus h.odd
    (VariableOrbitRayOrbitSum.primitive hw (mul_ne_zero t.ne_zero hi))
  have nz : r₀ ((S:O)*(1+u))≠0 := by
    rw [map_mul,map_intCast,map_add,map_one,residue]
    exact mul_ne_zero ds add
  have unit := VariableOrbitProjectWittDigit.unit nz
  obtain ⟨v,hv⟩ := (unit.dvd : (S:O)*(1+u) ∣ (d:O)*(1-u))
  refine ⟨v,(q:O)^m*v,rfl,?_,?_⟩
  · have e := congrArg ι hv
    have non : ι ((S:O)*(1+u)) ≠ 0 := (unit.map ι).ne_zero
    simp only [map_mul,map_intCast,map_sub,map_one,map_add,lift] at e non
    have ev : ι v=(d:L)/S*((1-sm t zᵢ)/(1+sm t zᵢ)) := by
      rw [div_mul_div_comm,eq_div_iff non,mul_comm,←e]
    rw [normalized,eq,map_mul,map_div₀,map_div₀,map_sub,map_add,map_one,map_intCast,map_intCast,
      Int.cast_mul,Int.cast_pow,Int.cast_natCast,map_mul,map_pow,map_natCast,ev]
    ring
  · have e := congrArg r₀ hv
    simp only [map_mul,map_intCast,map_sub,map_one,map_add,residue] at e
    rw [value,div_mul_div_comm,eq_div_iff (mul_ne_zero ds add),mul_comm,←e]

variable {β X : E} (ne : β≠0)
    (point : X^q = (β*normalized E (phase (z E h) i) N S)^2-β^2)
    [IsDedekindDomain (Cover q (β^2))]
local notation "Y" => β*normalized E zᵢ N S
local notation "P₀" => pointIdealClass X Y point

include large hm ns eq hi in
theorem lifts (t : (ZMod p)ˣ) [IsDedekindDomain (Cover q ((sm t β)^2))]
    (fix : Φ (sm t β)=sm t β) (hd : Φ ((sm t β)^2)=(sm t β)^2) :
    ∃ U R : ClassGroup (Cover q ((sm t β)^2)),
      U^(q^(m-1):ℕ)=classMap q (sm t) (map_pow (sm t) β 2) P₀/R ∧ R^2=1 ∧
      Reads q r₀ π (VariableSplitSigned.signedCharacter q (β:=sm t β) rfl
        ((map_ne_zero (sm t)).mpr ne) (D (classMap q Φ hd) (U^2)))
        (gap q (coeff q K d S) (value w ((t:ZMod p)*i))) := by
  obtain ⟨v,y,yv,ey,res⟩ := at_place E h hw ns eq hi t
  have shift : sm t Y = sm t β*ι y := by rw [map_mul,ey]
  have atL : (sm t X)^q = (sm t β*ι y)^2-(sm t β)^2 := by
    rw [←shift,←map_pow,point,map_sub,map_pow,map_pow]
  rw [VariableLocalization.point_class_map q (sm t) (map_pow (sm t) β 2)
    X Y point _ _ atL rfl shift]
  exact tower large hm rfl ((map_ne_zero (sm t)).mpr ne) hd fix yv atL res

end Global

#print axioms nonzero
#print axioms tower
#print axioms at_place
#print axioms lifts

end
end Proofs.Beal.VariableOrbitRankRationalWitt
