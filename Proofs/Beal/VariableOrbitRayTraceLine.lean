module

public import Proofs.Beal.VariableOrbitRayTraceTerminal
public import Proofs.Beal.VariableOrbitRayKilled
import Mathlib.Tactic

/-! # Tame lines and the arithmetic meaning of the early condition -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTraceLine
open NumberField VariableCover VariableLocalization VariableAmbient
open VariableExclusion (powerClass)
open VariableOrbitRayKernel (Line)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

section Lines
variable {I C : Type*} [CommGroup C] {H : I → Type*} [∀ v, CommGroup (H v)]
    {q g : ℕ} [Fact q.Prime] (σ : C →* C) (adm : C → Prop)
    (loc : ∀ v, C →* H v) (t : ∀ v, H v)

/-- For any nontrivial eigenvalue, the line condition is equivalent to
triviality of the local classes when the line generators are fixed. -/
theorem literal (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (tor : ∀ v, ∀ y : H v, y^q=1)
    (u : ∀ v, H v →* H v) (comm : ∀ v x, loc v (σ x)=u v (loc v x))
    (fix : ∀ v, u v (t v)=t v) {w : ℕ} (low : 1≤w) (high : w<q-1) (c : C) :
    Line σ adm loc t q g w c ↔
      adm c ∧ c≠1 ∧ (∀ v, loc v c=1) ∧ σ c=c^(g^w:ℕ) := by
  constructor
  · rintro ⟨_,_,ok,nz,places,eig⟩
    refine ⟨ok,nz,fun v => ?_,eig⟩
    obtain ⟨k,val⟩ := places v
    have e : (loc v c)^(g^w:ℕ)=(loc v c)^1 := by
      rw [pow_one,←map_pow,←eig,comm,val,map_zpow,fix]
    by_contra ne
    have root : (g:ZMod q)^w=1 := by
      simpa using VariableSplitMulti.eigen_eq (tor v _) ne e
    exact high.not_ge (Nat.le_of_dvd low ((gen.pow_eq_one_iff_dvd w).mp root))
  · rintro ⟨ok,nz,kill,eig⟩
    exact ⟨low,high.le,ok,nz,fun v => ⟨0,by rw [kill,zpow_zero]⟩,eig⟩
end Lines

variable {p q : ℕ} [Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [Finite K] [CharP K q]
    {M : Type*} [Field M] [Finite M] [CharP M q] (i : K →+* M)
    {E : Type*} [Field E] (small : (ZMod p)ˣ → E →+* T q K)
local notation "I" => (ZMod p)ˣ
local notation "KM" => T q M
local notation "inc" => VariableOrbitWittInclude.ext q i

theorem extend (f : I → E →+* KM) (pair : ∀ d y, f d y=inc (small d y))
    (d : I) (x : PowerClasses q E) :
    powerMap q (f d) x = powerMap q inc (powerMap q (small d) x) := by
  obtain ⟨v,rfl⟩ := VariableOrbitInflation.onto x
  exact congrArg (powerClass q) (Units.ext (pair d (v:E)))

/-- An equivalent early condition independent of the ambient field,
its line generators, and any choices of local divisions. -/
theorem early (f : I → E →+* KM) (pair : ∀ d y, f d y=inc (small d y))
    (t : I → PowerClasses q KM) (σ : PowerClasses q E →* PowerClasses q E)
    (adm : PowerClasses q E → Prop) (g m : ℕ) :
    (1<m → ∀ c, Line (H:=fun _ : I => PowerClasses q KM)
      σ adm (fun d => powerMap q (f d)) t q g 1 c → ∃ d, powerMap q (small d) c≠1) ↔
    (1<m → ∀ c, c≠1 → adm c → σ c=c^g → ∃ d, powerMap q (small d) c≠1) := by
  constructor
  · intro hyp hm c ne ok eig
    by_contra! zero
    have line (d : I) : VariableOrbitAffineEnd.On (t d) (powerMap q (f d) c) := by
      refine ⟨0,?_⟩
      rw [extend i small f pair,zero,map_one,zpow_zero]
    obtain ⟨d,bad⟩ := hyp hm c ⟨le_rfl,Nat.sub_pos_of_lt hq.out.one_lt,ok,ne,line,
      by rw [pow_one,eig]⟩
    exact bad (zero d)
  · rintro hyp hm c ⟨_,_,ok,ne,_,eig⟩
    rw [pow_one] at eig
    exact hyp hm c ne ok eig

#print axioms literal
#print axioms extend
#print axioms early

end
end Proofs.Beal.VariableOrbitRayTraceLine
