module

public import Proofs.Beal.VariableOrbitSumCoefficients
import Mathlib.Tactic

/-! # An exact rank test with support at most three -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSumRank
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitSumCoefficients
variable {I : Type*} {q : ℕ} [Fact q.Prime] (x y z : I → ZMod q)

theorem scalar (a : ZMod q) (u : List (I × ℤ)) :
    score (fun i => a*x i) u = a*score x u := by
  simpa only [zero_mul,add_zero] using linear x x a 0 u

theorem collinear {i : I} (nz : x i≠0) (zero : ∀ j, det x z i j=0) :
    ∀ j, z j=(z i/x i)*x j := by
  intro j
  have h := zero j
  unfold det at h
  field_simp
  linear_combination h

theorem rank_one :
    (∃ u : List (I × ℤ), u.length ≤ 2 ∧ score x u=0 ∧ score z u≠0) ↔
    ¬∃ a, ∀ i, z i=a*x i := by
  constructor
  · rintro ⟨u,_,hx,hz⟩ ⟨a,ha⟩
    apply hz
    rw [show z=(fun i => a*x i) from funext ha,scalar,hx,mul_zero]
  intro indep
  by_cases h : ∃ i, x i≠0
  · obtain ⟨i,hi⟩ := h
    by_cases e : ∃ j, det x z i j ≠ 0
    · obtain ⟨j,hj⟩ := e
      exact ⟨pair x i j,le_rfl,one x z hj⟩
    · push Not at e
      exact (indep ⟨_,collinear x z hi e⟩).elim
  push Not at h
  have hz : ∃ j, z j≠0 := by
    by_contra! no
    exact indep ⟨0,fun j => by rw [no,zero_mul]⟩
  obtain ⟨j,hj⟩ := hz
  exact ⟨[(j,1)],by simp,by simp [score,h],by simp [score,hj]⟩

theorem plane {i j : I} (nz : det x y i j ≠ 0) (zero : ∀ k, volume x y z i j k=0) :
    ∃ a b, ∀ k, z k=a*x k+b*y k := by
  refine ⟨det z y i j / det x y i j,det x z i j / det x y i j,fun k => ?_⟩
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,eq_div_iff nz]
  have h := zero k
  unfold volume det at h
  unfold det
  linear_combination h

theorem rank_two :
    (∃ u : List (I × ℤ), u.length ≤ 3 ∧ score x u=0 ∧ score y u=0 ∧ score z u≠0) ↔
    ¬∃ a b, ∀ i, z i=a*x i+b*y i := by
  constructor
  · rintro ⟨u,_,hx,hy,hz⟩ ⟨a,b,eq⟩
    apply hz
    rw [show z=(fun i => a*x i+b*y i) from funext eq,linear,hx,hy,mul_zero,mul_zero,zero_add]
  intro indep
  by_cases detnz : ∃ i j, det x y i j≠0
  · obtain ⟨i,j,h⟩ := detnz
    by_cases e : ∃ k, volume x y z i j k≠0
    · obtain ⟨k,hk⟩ := e
      exact ⟨triple x y i j k,le_rfl,two x y z hk⟩
    push Not at e
    exact (indep (plane x y z h e)).elim
  push Not at detnz
  by_cases h : ∃ i, x i≠0
  · obtain ⟨i,hi⟩ := h
    obtain ⟨u,le,hx,hz⟩ := (rank_one x z).mpr (by
      rintro ⟨a,ha⟩
      exact indep ⟨a,0,fun j => by rw [ha,zero_mul,add_zero]⟩)
    refine ⟨u,by omega,hx,?_,hz⟩
    rw [show y=(fun j => y i/x i*x j) from funext (collinear x y hi (detnz i)),scalar,hx,mul_zero]
  push Not at h
  obtain ⟨u,le,hy,hz⟩ := (rank_one y z).mpr (by
    rintro ⟨b,hb⟩
    exact indep ⟨0,b,fun j => by rw [hb,zero_mul,zero_add]⟩)
  refine ⟨u,by omega,?_,hy,hz⟩
  rw [show x=(fun j => 0*y j) from funext (fun j => by rw [h,zero_mul]),scalar,zero_mul]

#print axioms rank_one
#print axioms rank_two

end
end Proofs.Beal.VariableOrbitSumRank
