module

public import Proofs.Beal.VariableOrbitBadDescent
public import Proofs.Beal.VariableSplitTameCriterion
import Mathlib.Tactic

/-! # An arithmetic criterion with mixed shifts and independent choices of places

The exceptional lines at one weight can be specified projectively.
Only the second obstruction uses sel. The kernel test still uses every
place, independently of how many are selected at the second stage. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBadCriterion
open VariableCover VariableLocalization VariableSplitThirdChain VariableSplitStable
open VariableSplitTameCriterion VariableSplitTameArithmetic VariableOrbitBadDescent
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
  {k E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E] [NumberField E] {d : k}
  [IsDedekindDomain (Cover q d)] [Fact (Irreducible (branchPoly d))]
  (r : k) (hr : IsPrimitiveRoot r q) (β : E) (hb : β^2=algebraMap k E d)
  (σ : E →+* E) (X : ClassGroup (Cover q d)) (m : ℕ)

variable (cop : (Module.finrank k E).Coprime q) (g : ℕ) (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (s : k →+* k) (sd : s d=d) (sr : s r=r^g)
    (ext : σ.comp (algebraMap k E)=(algebraMap k E).comp s) (sb : σ β=β)
    (fixed : classMap q s sd X = X)
    {I : Type*} {K : I → Type*} [∀ v, Field (K v)] [∀ v, CharZero (K v)]
    (e b : ∀ v, K v) [∀ v, IsDedekindDomain (Cover q (e v))]
    (i : ∀ v, k →+* K v) (fe : ∀ v, i v d=e v) (f : ∀ v, E →+* K v)
    (sq : ∀ v, (f v).comp (algebraMap k E)=i v)
    (h : ∀ v, b v ^ 2=e v) (ne : ∀ v, b v≠0) (sign : ∀ v, f v β=b v)
    (u : ∀ v, K v →+* K v) (ub : ∀ v, u v (b v)=b v) (uf : ∀ v x, f v (σ x)=u v (f v x))

variable (A : ∀ v, ClassGroup (Cover q (e v)))
    (root : ∀ v, classMap q (i v) (fe v) X=A v^(q^m:ℕ))
    (ℓ : I → ℕ) (W : ∀ v, ClassGroup (Cover q (e v)))
    (lift : ∀ v, (D (rotateClass (d:=e v) (i v r)
      (hr.map_of_injective (i v).injective).pow_eq_one))^[ℓ v] (W v)=generator q (b v) (h v))
    (nz : ∀ v, VariableSplitSigned.signedCharacter q (h v) (ne v) (W v)≠1)
    (test : ∃ v, ∀ a : ℤ, VariableSplitSigned.signedCharacter q (h v) (ne v) (A v) ≠
      (VariableSplitSigned.signedCharacter q (h v) (ne v) (W v))^a)
    (S : Finset ℕ) (tests : VariableSplitWeights.Tests q S)
    {P : ℕ → Type*} (sel : ∀ w, P w → I) (safe : Safe q g S ℓ sel)
    (nb : β≠0) (j : E →+* E) (ji : j.comp (algebraMap k E)=algebraMap k E)
    (jb : j β= -β)
    (missing : ∀ x, Admissible q β j x → Missing g ℓ (powerMap q σ) x)

section Family
variable (lines : ℕ → PowerClasses q E → Prop)
    (kernel : ∀ x, Admissible q β j x → (∀ v, powerMap q (f v) x=1) →
      ∃ t : ℕ → PowerClasses q E, x=∏ w ∈ S, t w ∧ ∀ w ∈ S,
        (t w=1 ∨ ∃ c, lines w c ∧ ∃ a : ℕ, t w=c^a) ∧ powerMap q σ (t w)=t w^(g^w:ℕ))
    (block : ∀ w ∈ S, ∀ c, lines w c →
      Blocked q β (K:=fun z => K (sel w z)) (fun z => i (sel w z)) c)

include hb nb cop gen sr ext sb fixed sq sign ub uf root lift nz test tests safe ji jb missing kernel block in
/-- Each nontrivial component need only be a power of some tested
class at that weight. There is no independence assumption within one weight. -/
theorem family : False := by
  let _ := cover_dedekind q (show algebraMap k E d ≠ 0 by rw [←hb];exact pow_ne_zero _ nb)
  have adm (Q : ClassGroup (Cover q d)) : Admissible q β j (signedCharacter q β hb Q) := by
    refine ⟨?_,inverted β hb nb j ji jb Q⟩
    rw [←base β hb nb]
    exact VariableSplitGoodPrime.representative hb nb _
  refine VariableOrbitBadDescent.excluded r hr β hb σ X m cop g gen s sd sr ext sb fixed
    e b i fe f sq h ne sign u ub uf A root ℓ W lift nz test S tests sel safe
    (fun Q => missing _ (adm Q))
    (fun w t => t=1 ∨ ∃ c, lines w c ∧ ∃ a : ℕ, t=c^a) (fun Q => kernel _ (adm Q)) ?_
  intro w hw Q line nonzero twice
  obtain ⟨c,hc,a,ha⟩ := line.resolve_left nonzero
  exact VariableSplitTameArithmetic.block (K:=fun z => K (sel w z)) (e:=fun z => e (sel w z))
    hb nb r hr (fun z => i (sel w z)) (fun z => fe (sel w z)) (block w hw c hc)
    Q a ha nonzero twice

end Family

variable (basis : ℕ → PowerClasses q E)
    (eig : ∀ w ∈ S, powerMap q σ (basis w) = basis w ^ (g^w:ℕ))
    (kernel : ∀ x, Admissible q β j x → (∀ v, powerMap q (f v) x=1) →
      ∃ a : ℕ → ℕ, x=∏ w ∈ S, basis w ^ a w)
    (block : ∀ w ∈ S, Blocked q β (K:=fun z => K (sel w z)) (fun z => i (sel w z)) (basis w))

include hb nb cop gen sr ext sb fixed sq sign ub uf root lift nz test tests safe ji jb missing eig kernel block in
/-- One generator per exceptional weight. The degree-q field and the
selection of places in Blocked can depend on the weight. -/
theorem excluded : False := by
  refine family r hr β hb σ X m cop g gen s sd sr ext sb fixed e b i fe f sq h ne sign
    u ub uf A root ℓ W lift nz test S tests sel safe nb j ji jb missing
    (fun w c => c=basis w) ?_ ?_
  · intro x hx zero
    obtain ⟨a,ha⟩ := kernel x hx zero
    refine ⟨fun w => basis w ^ a w,ha,fun w hw => ⟨.inr ⟨_,rfl,a w,rfl⟩,?_⟩⟩
    rw [map_pow,eig w hw,pow_right_comm]
  · rintro w hw c rfl
    exact block w hw

#print axioms family
#print axioms excluded

end
end Proofs.Beal.VariableOrbitBadCriterion
