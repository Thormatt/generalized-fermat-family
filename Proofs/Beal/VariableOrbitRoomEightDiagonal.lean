module

public import Proofs.Beal.VariableOrbitRankRationalExclude
public import Proofs.Beal.VariableOrbitRoomCapacity
public import Proofs.Beal.VariableOrbitRoomEightRead
import Mathlib.Tactic

/-! # The positive diagonal forces at least seven dimensions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomEightDiagonal
noncomputable section
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open NumberField VariableCover VariableAmbient
open VariableOrbitRayTraceBranch (small)
open VariableOrbitRankRationalData (data)
open VariableOrbitRankRationalGeometry (geometry global_zero)
open VariableOrbitRankRationalLocal (power ann)
open VariableOrbitJacobiLinear (Certificate)
open VariableRealFactor (O quadratic delta)

variable {p q : ℕ} [hp : Fact p.Prime] [Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (hw : IsPrimitiveRoot w p) (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (limit : VariableOrbitRoomCapacity.Limit E h) (big : 32<p) (large : 7≤q)
    {witness : ℕ → ℕ} (base : Certificate q (-1:(ZMod p)ˣ) witness)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1)
    (cop : q.Coprime (orderOf (q:ZMod p)))
local notation "sm" => small E h hw

include E ho hv hw ord gen limit big large base degree size cop

theorem exclude
    {a b u : ℤ} {e k : ℕ} {y : O B} (ab : IsCoprime a b)
    (sum : a+b=(p:ℤ)^e*u^q) (depth : (q:ℤ)^2 ∣ a-b)
    (factor : (p:O B)^(2*k)*quadratic hv a b = (4-delta hv)*y^q) : False := by
  let β : E := (p:E)^(e+k)/2
  have scale : 2*β=(p:E)^(e+k) := by unfold β; ring
  have ne : β≠0 := div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)) (by norm_num)
  let _ : IsDedekindDomain (Cover q (β^2)) := cover_dedekind q (pow_ne_zero _ ne)
  let _ : ∀ t : (ZMod p)ˣ, IsDedekindDomain (Cover q ((sm t β)^2)) :=
    fun t => cover_dedekind q (pow_ne_zero _ ((map_ne_zero (sm t)).mpr ne))
  have geo := geometry E h hv hw ord gen ne scale base cop
  obtain ⟨ns,m,d,hm,eq,nd⟩ := VariableOrbitProjectDepth.extract h.odd (by omega) ab sum depth
  have low := VariableOrbitRoomCapacity.endpoint (A:=(ZMod p)ˣ → PowerClasses q (T q K))
    E h hw ord (RingHom.id K) gen (data E h hw gen ne scale)
    limit geo (VariableOrbitRankRationalRoots.read E h hw ne scale) (power E h hw ord ne scale cop)
    VariableOrbitRankRationalRestrict.divide
    (global_zero E h hv hw gen ne scale base) (ann E h hw ne scale) (m-1)
  have ind := VariableOrbitRoomEightRational.independent hw big h.ne.symm (by omega) base degree size
  have nz := VariableOrbitRankRationalWitt.nonzero q K large nd ns
  apply VariableOrbitRoomEightRead.obstruction low (Pi.evalMonoidHom _ 1) nz ind
  intro j
  have hi : VariableOrbitRoomEightRational.labels p j ≠ 0 :=
    VariableOrbitRoomEight.ray_ne big (VariableOrbitRoomEightRational.first j)
  have pt := VariableOrbitRankRationalPoints.setup E h gen hv ho.out ab sum ns scale ne factor hi
  obtain ⟨x,y,pow,signal⟩ := VariableOrbitRankRationalRoots.roots E h hw ord gen ne scale
    large hm ns eq hi pt
  have sig := signal 1
  rw [Units.val_one,one_mul] at sig
  exact ⟨x,y,pow,sig⟩

#print axioms exclude

end
end Proofs.Beal.VariableOrbitRoomEightDiagonal
