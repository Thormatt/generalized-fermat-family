module

public import Proofs.Beal.VariableOrbitMotionSelection
import Mathlib.Tactic

/-! # All tame weights with a mismatch test on the weight-one classes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMotionExclusion
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCover VariableLocalization VariableSplitThirdChain VariableSplitStable
open VariableSplitTameCriterion VariableOrbitLineBlock
open VariableOrbitLineDescent (Terminal)
open VariableOrbitLastDescent
open VariableOrbitLastPreimage (active offset)
open VariableOrbitMotionSelection (Mismatch)
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
  {k : Type*} {E : Type} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E] [NumberField E] {d : k}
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
    (nb : β≠0) (j : E →+* E) (ji : j.comp (algebraMap k E)=algebraMap k E)
    (jb : j β= -β)
    (lines : ℕ → PowerClasses q E → Prop)
    {P : ℕ → PowerClasses q E → Type*} (sel : ∀ w c, P w c → I)

local notation "a₀" => fun v => VariableSplitSigned.signedCharacter q (h v) (ne v) (A v)
local notation "t₀" => fun v => VariableSplitSigned.signedCharacter q (h v) (ne v) (W v)
local notation "φ" => powerMap q σ
local notation "π" => fun v => powerMap q (f v)
local notation "χ" => signedCharacter q β hb
local notation "δ" => D (rotateClass (d:=d) r hr.pow_eq_one)
local notation "adm" => Admissible q β j

variable (kernel : Kernel (C:=PowerClasses q E) (H:=fun v => PowerClasses q (K v))
      q g (powerMap q σ) (Admissible q β j) (fun v => powerMap q (f v))
      (fun v => VariableSplitSigned.signedCharacter q (h v) (ne v) (W v)) lines)
    (stop : Terminal (C:=PowerClasses q E) (H:=fun v => PowerClasses q (K v))
      m (powerMap q σ) (Admissible q β j) (fun v => powerMap q (f v))
      (fun v => VariableSplitSigned.signedCharacter q (h v) (ne v) (W v))
      (fun v => VariableSplitSigned.signedCharacter q (h v) (ne v) (A v)))
    (blocked : ∀ w c, w≠1 → lines w c →
      Blocked q g w β (K:=fun z => K (sel w c z)) (fun z => i (sel w c z))
        (fun z => ℓ (sel w c z)) (fun z => VariableSplitSigned.signedCharacter q
          (h (sel w c z)) (ne (sel w c z)) (W (sel w c z))) c)



private theorem signed_power {G : Type*} [CommGroup G] {x y : G} {a : ℕ}
    (h : x^a=(y^a)⁻¹) : (x*y)^a=1 := by rw [mul_pow,h,inv_mul_cancel]

include hb nb cop gen sr ext sb fixed sq sign ub uf root lift nz ji jb kernel stop blocked in
theorem excluded (V : Eˣ) (hv : (V:E)=((2*β)⁻¹)^2)
    (pick : PowerClasses q E → Bool → I)
    (motion : ∀ c, lines 1 c → c≠1 → powerMap q j c=c⁻¹ → ∀ last, Needed m last →
      let v := pick c last
      Mismatch q V (f v) c (t₀ v) (a₀ v) last) : False := by
  have ζ := hr.map_of_injective (algebraMap k E).injective
  refine VariableOrbitLastCriterion.excluded (J:=fun _ _ => Unit) r hr β hb σ X m cop g gen s sd sr ext sb fixed
    e b i fe f sq h ne sign u ub uf A root ℓ W lift nz nb j ji jb
    (fun w c => lines w c ∧ c≠1 ∧ powerMap q j c=c⁻¹) sel ?_ stop
    (fun w c hw hc => blocked w c hw hc.1) (fun c last _ => pick c last) ?_
  · intro x hx nx all n wt
    obtain ⟨w,c,a,low,high,line,eig,pow⟩ := kernel x hx nx all n wt
    have live : c≠1 := by rintro rfl;exact nx (pow.trans (one_pow _))
    have nd : ¬q ∣ a := by
      rintro ⟨l,rfl⟩
      apply nx
      rw [pow,pow_mul,VariableKernel.classes_exponent,one_pow]
    have inv : powerMap q j c=c⁻¹ := by
      have eq := hx.2
      rw [pow,map_pow] at eq
      apply eq_inv_of_mul_eq_one_left
      apply (pow_eq_one_iff_of_coprime ((Fact.out : q.Prime).coprime_iff_not_dvd.mpr nd)).mp
      exact ⟨VariableKernel.classes_exponent _,signed_power (G:=PowerClasses q E) eq⟩
    exact ⟨w,c,a,low,high,⟨line,live,inv⟩,eig,pow⟩
  · rintro c ⟨line,live,inv⟩ last need
    let v := pick c last
    exact VariableOrbitMotionSelection.blocked j V (f v) (i v) (b v) (t₀ v) (a₀ v)
      g (ℓ v) m last ζ inv ji jb hv (sq v) (ne v) live (motion c line live inv last need)

#print axioms excluded

end
end Proofs.Beal.VariableOrbitMotionExclusion
