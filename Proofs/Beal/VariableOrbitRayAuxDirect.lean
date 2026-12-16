module

public import Proofs.Beal.VariableOrbitRayAuxRoots
import Mathlib.Tactic

/-! # Keep the ideal root in the real descent without principalizing it -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAuxDirect
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableRealFactor VariableRealUnit VariableUnits
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCMField K] {z : K} (hz : IsPrimitiveRoot z p)

/-- An element whose principal ideal is a qth power. The ideal root
is not required to have a generator. -/
def Virtual (q : ℕ) (u : O K) : Prop := ∃ I : Ideal (O K), I^q = Ideal.span {u}

/-- Check only virtual units occurring as rational residues of the two
real branch equations. -/
def Test (q : ℕ) : Prop :=
  ∀ (u : O K), Virtual q u → ∀ r : ℤ, ¬ (q:ℤ)∣r →
    (q:O K)^2 ∣ u-(r:O K) → ∀ {a b : ℤ}, IsCoprime a b →
    ∀ {H : O K}, H=1 ∨ H=delta hz → ∀ n : ℕ,
      (p:O K)^n * quadratic hz a b = H*u → ∃ y : O K, u=y^q

omit [NumberField K] [IsCMField K] hp hq in
theorem twist {u : O K} (hu : Virtual q u) (v : (O K)ˣ) (w : O K) :
    Virtual q ((v:O K)*u*w^q) := by
  obtain ⟨I,hI⟩ := hu
  refine ⟨I*Ideal.span {w},?_⟩
  have eq : Ideal.span {(v:O K)*u} = Ideal.span {u} := by
    apply Ideal.span_singleton_eq_span_singleton.mpr
    exact Associated.symm ⟨v,mul_comm _ _⟩
  rw [mul_pow,hI,Ideal.span_singleton_pow,←eq,Ideal.span_singleton_mul_span_singleton]

include hz

omit hq in
theorem virtual (hpo : Odd p) {a b c : ℤ}
    {e : ℕ} (hab : IsCoprime a b) (he : a^p+b^p = c^q)
    (cases : e = 0 ∨ e = 1) (ram : e = 1 ↔ (p : ℤ) ∣ a+b) :
    ∃ u : O K, Virtual q u ∧ quadratic hz a b = (delta hz)^e * u := by
  obtain ⟨G,I,hG,hI⟩ := power_ideal hz hpo hab he cases ram
  refine ⟨Algebra.intNorm (O K) (𝓞 K) G,⟨Ideal.relNorm (O K) I,?_⟩,?_⟩
  · rw [←map_pow,hI,Ideal.relNorm_singleton]
  rw [quadratic_norm,hG,map_mul,map_pow,delta]

theorem axis_root (hpo : Odd p) (detect : Test hz q)
    {a b c : ℤ} (hab : IsCoprime a b) (he : a^p+b^p = c^q)
    (hs : ¬ (p : ℤ) ∣ a+b) (ha : (q : ℤ)^2 ∣ a*b) :
    ∃ y : O K, quadratic hz a b = y^q := by
  have hcop : IsCoprime (a+b) (a*b) := IsCoprime.mul_right
    (by simpa using hab.symm.mul_add_left_left 1) (by simpa using hab.add_mul_left_left 1)
  have hq' : ¬ (q : ℤ) ∣ (a+b)^2 := by
    have prime := Nat.prime_iff_prime_int.mp hq.out
    intro h
    exact prime.not_isUnit (hcop.isUnit_of_dvd' (prime.dvd_of_dvd_pow h)
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans ha))
  obtain ⟨u,hv',hQ⟩ := virtual hz hpo hab he (e:=0) (.inl rfl) (by simp [hs])
  rw [pow_zero,one_mul] at hQ
  suffices ∃ y : O K, (p:O K)^0*quadratic hz a b = 1*y^q by simpa using this
  suffices (q:O K)^2 ∣ u-(((a+b)^2:ℤ):O K) by
    obtain ⟨y,hy⟩ := detect u hv' _ hq' this hab (H:=1) (.inl rfl) 0 (by simpa using hQ)
    exact ⟨y,by simpa using hQ.trans hy⟩
  rw [← hQ,quadratic,Int.cast_pow,Int.cast_add,sub_right_comm,sub_self,zero_sub]
  have ha' := map_dvd (Int.castRingHom (O K)) ha
  simp only [Int.coe_castRingHom,Int.cast_pow,Int.cast_mul,Int.cast_natCast] at ha'
  exact dvd_neg.mpr (dvd_mul_of_dvd_right ha' _)

theorem diagonal_root (cop : q.Coprime p) (detect : Test hz q)
    {a b : ℤ} (hab : IsCoprime a b) {u : O K} (hv' : Virtual q u) (n : ℕ)
    (hd : (q : ℤ)^2 ∣ a+b) (hu : ¬ (q : ℤ) ∣ a*b)
    (hQ : (p : O K)^n * quadratic hz a b = delta hz * u) :
    ∃ y : O K, (p : O K)^n * quadratic hz a b = delta hz * y^q := by
  have hr : ¬ (q : ℤ) ∣ -((p : ℤ)^n*(a*b)) := by
    rw [dvd_neg]
    intro h
    have prime := Nat.prime_iff_prime_int.mp hq.out
    exact prime.not_isUnit (cop.isCoprime.isUnit_of_dvd' dvd_rfl
      (prime.dvd_of_dvd_pow ((prime.dvd_or_dvd h).resolve_right hu)))
  have hcop : IsCoprime ((q : O K)^2) (delta hz) := by
    have h : IsCoprime (q : O K) (p : O K) := by
      simpa using cop.isCoprime.intCast (R := O K)
    exact h.pow.of_isCoprime_of_dvd_right (delta_dvd hz)
  have congr : (q : O K)^2 ∣ u - ((-((p : ℤ)^n*(a*b))) : ℤ) := by
    apply hcop.dvd_of_dvd_mul_left
    rw [mul_sub,← hQ,quadratic]
    push_cast
    have hd' := map_dvd (Int.castRingHom (O K)) hd
    simp only [Int.coe_castRingHom,Int.cast_add,Int.cast_pow,Int.cast_natCast] at hd'
    convert dvd_mul_of_dvd_right
      (hd'.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) ((p:O K)^n) using 1
    ring
  obtain ⟨y,hy⟩ := detect u hv' _ hr congr hab (.inr rfl) n hQ
  exact ⟨y,by rwa [←hy]⟩

theorem unramified_root (hpo : Odd p) (cop : q.Coprime p)
    (detect : Test hz q)
    {k m : ℕ} (hk : (p-1)*k = 1+q*m)
    {a b c : ℤ} (hab : IsCoprime a b) (he : a^p+b^p = c^q)
    (hs : ¬ (p : ℤ) ∣ a+b) (hd : (q : ℤ)^2 ∣ a+b) (hu : ¬ (q : ℤ) ∣ a*b) :
    ∃ y : O K, (p : O K)^(2*k) * quadratic hz a b = delta hz * y^q := by
  obtain ⟨u,hv',hQ⟩ := virtual hz hpo hab he (e:=0) (.inl rfl) (by simp [hs])
  rw [pow_zero,one_mul] at hQ
  obtain ⟨v,hv⟩ := ramification_scale hz
  apply diagonal_root hz cop detect hab (twist hv' (v^k) ((delta hz)^m)) (2*k) hd hu
  rw [hQ,pow_mul,← hv,mul_pow,← pow_mul,hk,pow_add,pow_one,
    Units.val_pow_eq_pow_val,← pow_mul,Nat.mul_comm m q]
  ring

theorem ramified_root (hpo : Odd p) (cop : q.Coprime p)
    (detect : Test hz q)
    {a b c : ℤ} (hab : IsCoprime a b) (he : a^p+b^p = c^q)
    (hs : (p : ℤ) ∣ a+b) (hd : (q : ℤ)^2 ∣ a+b) (hu : ¬ (q : ℤ) ∣ a*b) :
    ∃ y : O K, quadratic hz a b = delta hz * y^q := by
  obtain ⟨u,hv',hQ⟩ := virtual hz hpo hab he (e:=1) (.inr rfl) (by simp [hs])
  simpa only [pow_zero,one_mul] using
    diagonal_root hz cop detect hab hv' 0 hd hu (by simpa using hQ)

#print axioms twist
#print axioms virtual
#print axioms axis_root
#print axioms diagonal_root
#print axioms unramified_root
#print axioms ramified_root

end
end Proofs.Beal.VariableOrbitRayAuxDirect
