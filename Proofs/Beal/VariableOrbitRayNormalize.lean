module

public import Proofs.Beal.VariableSplitSymbolSupport
public import Proofs.Beal.VariableDetection
import Mathlib.Tactic

/-! # Local normalization of a virtual power class

If the valuation of w is divisible by q, divide by a q-th power
chosen using surjectivity of the discrete valuation. In every extension
above that prime the correspondingly rescaled radical is a local unit.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayNormalize
open NumberField IsDedekindDomain
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 4600

variable {q : ℕ} {E L : Type*} [Field E] [NumberField E]

theorem normalize (v : HeightOneSpectrum (𝓞 E)) {w : E} (nw : w≠0)
    (ord : (q:ℤ) ∣ WithZero.log (v.valuation E w)) :
    ∃ c : E, c≠0 ∧ v.valuation E (w/c^q)=1 := by
  obtain ⟨m,hm⟩ := ord
  obtain ⟨c,hc⟩ := v.valuation_surjective E (WithZero.exp m)
  have nz : v.valuation E c ≠ 0 := hc ▸ WithZero.exp_ne_zero
  refine ⟨c,(v.valuation E).ne_zero_iff.mp nz,?_⟩
  have hw := WithZero.exp_log ((v.valuation E).ne_zero_iff.mpr nw)
  rw [hm,←nsmul_eq_mul,WithZero.exp_nsmul] at hw
  rw [map_div₀,map_pow,hc,hw,div_self ((v.valuation E).ne_zero_iff.mpr nw)]

variable [Field L] [NumberField L] [Algebra E L] [NeZero q]

theorem radical (v : HeightOneSpectrum (𝓞 E)) (Q : HeightOneSpectrum (𝓞 L))
    [Q.asIdeal.LiesOver v.asIdeal] {w : E} (nw : w≠0)
    (ord : (q:ℤ) ∣ WithZero.log (v.valuation E w))
    {α : L} (root : α^q = algebraMap E L w) :
    ∃ c : E, c≠0 ∧ Q.valuation L (α / algebraMap E L c)=1 ∧
      (α / algebraMap E L c)^q = algebraMap E L (w/c^q) := by
  obtain ⟨c,nc,u⟩ := normalize v nw ord
  have eq : (α / algebraMap E L c)^q = algebraMap E L (w/c^q) := by
    rw [div_pow,root,map_div₀,map_pow]
  refine ⟨c,nc,?_,eq⟩
  apply VariableSplitSymbolSupport.unit_pow Q (NeZero.ne q)
  rw [eq,←v.valuation_liesOver L Q,u,one_pow]

#print axioms normalize
#print axioms radical
end
end Proofs.Beal.VariableOrbitRayNormalize
