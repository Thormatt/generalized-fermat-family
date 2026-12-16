module

public import Proofs.Beal.VariableOrbitOddMomentFold
import Mathlib.Tactic

/-! # The two periodic halves of the quotient digit -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentCarry
open Finset VariableOrbitOddMoment VariableOrbitOddMomentFold
noncomputable section
set_option maxHeartbeats 900000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {l d : ZMod q} {R : Type*} [Field R] [Algebra (ZMod q) R]

def atom (l d : ZMod q) (n : ℕ) : ZMod q :=
  -(l^n) * (if (n:ZMod q)=0 then d/l else (n:ZMod q)⁻¹)

abbrev span (q : ℕ) := q*(q-1)

theorem atom_step (l d : ZMod q) (n j : ℕ) :
    atom l d (n+j*q) = atom l d n * l^j := by
  rw [atom,atom,pow_add,Nat.mul_comm j q,pow_mul,ZMod.pow_card]
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero]
  ring

theorem atom_seq (h : l ≠ 0) (i) (hi : i ∈ Ico 1 (q+1)) (j : ℕ) :
    atom l d (i+j*q) = carry q l d i*l^j := by
  rw [atom_step]
  congr 1
  by_cases H : i=q
  · subst i
    rw [atom,carry,ZMod.pow_card,ZMod.natCast_self,ite_eq_left rfl,ite_eq_left rfl,
      neg_mul,mul_div_cancel₀ _ h]
  have n : (i:ZMod q) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    have u := mem_Ico.mp hi
    exact Nat.not_dvd_of_pos_of_lt u.1 (by omega)
  rw [atom,carry,ite_eq_right H,ite_eq_right n,div_eq_mul_inv]

theorem span_pos (q : ℕ) [h : Fact q.Prime] : 0 < span q :=
  Nat.mul_pos h.out.pos (Nat.sub_pos_of_lt h.out.one_lt)

theorem period {f : ℕ → ZMod q} (nl : l ≠ 0)
    (s : ∀ n j : ℕ, f (n+j*q) = f n * l^j)
    {m n : ℕ} (eq : m ≡ n [MOD span q]) : f m=f n := by
  have r (x : ℕ) : f x=f (x % span q) := by
    conv_lhs => rw [←Nat.mod_add_div x (span q)]
    rw [span,mul_comm q (q-1),mul_right_comm _ q (x / _),s,pow_mul,
      ZMod.pow_card_sub_one_eq_one nl,one_pow,mul_one]
  exact (r m).trans ((congrArg f eq).trans (r n).symm)

def label (q a n : ℕ) : ℕ := a+span q-n%span q

def series (a : ℕ) (l d : ZMod q) (n : ℕ) := averaged a l (atom l d) n

def row (a : ℕ) (l d : ZMod q) (n : ℕ) :=
  series a l d n - series a l d (label q a n)

theorem series_step (a : ℕ) (l d : ZMod q) (n j : ℕ) :
    series a l d (n+j*q) = series a l d n * l^j := by
  unfold series averaged
  rw [div_mul_eq_mul_div, sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [add_right_comm,atom_step]

theorem series_mod (nl : l ≠ 0) {a b m n : ℕ}
    (ab : a ≡ b [MOD span q]) (mn : m ≡ n [MOD span q]) :
    series a l d m=series b l d n := by
  have e : a ≡ b [MOD q-1] := ab.of_dvd (dvd_mul_left _ _)
  have w (i : ℕ) : l^i=l^(i%(q-1)) := by
    conv_lhs => rw [←Nat.mod_add_div i (q-1)]
    rw [pow_add,pow_mul,ZMod.pow_card_sub_one_eq_one nl,one_pow,mul_one]
  unfold series averaged
  rw [w a,w b,show a%(q-1)=b%(q-1) from e]
  congr 1
  exact sum_congr rfl fun j _ =>
    period nl (atom_step l d) (mn.add (ab.mul_left j))

theorem label_eq (q a n : ℕ) [Fact q.Prime] : label q a n+n ≡ a [MOD span q] := by
  have h := Nat.mod_lt n (span_pos q)
  have e := Nat.ModEq.add_left (label q a n) (Nat.mod_modEq n (span q)).symm
  rw [label, Nat.sub_add_cancel (by omega : n % span q ≤ a+span q)] at e
  exact e.trans (by simp [Nat.ModEq])

theorem reflected_step (a : ℕ) (nl : l ≠ 0) (d : ZMod q) (n j : ℕ) :
    series a l d (label q a (n+j*q)) = series a l d (label q a n) * (l⁻¹)^j := by
  have h : label q a (n+j*q)+j*q ≡ label q a n [MOD span q] := by
    apply Nat.ModEq.add_right_cancel' n
    rw [add_assoc,add_comm (j*q)]
    exact (label_eq q a _).trans (label_eq q a n).symm
  rw [inv_pow,←div_eq_mul_inv,eq_div_iff (pow_ne_zero _ nl),←series_step]
  exact series_mod nl (Nat.ModEq.refl a) h

theorem row_eq (nl : l ≠ 0) {a p n : ℕ} (pa : p ≡ a [MOD span q]) (hn : n ≤ p) :
    folded p l (atom l d) n = row a l d n := by
  have mn : p-n ≡ label q a n [MOD span q] := by
    apply Nat.ModEq.add_right_cancel' n
    rw [Nat.sub_add_cancel hn]
    exact pa.trans (label_eq q a n).symm
  exact congrArg₂ (· - ·) (series_mod nl pa (Nat.ModEq.refl n)) (series_mod nl pa mn)

theorem reads (lt : q<p) (nl : l ≠ 0) (hl : l ≠ 1) (d : ZMod q)
    {a : ℕ} (pa : p ≡ a [MOD span q]) : Reads R p l d (row a l d) := by
  intro t ht
  rw [←VariableOrbitOddMomentFold.reads lt hl (atom l d) (atom_seq nl) t ht]
  apply sum_congr rfl
  intro i hi
  rw [row_eq nl pa (mem_Ico.mp hi).2.le]

theorem anti (nl : l ≠ 0) (d : ZMod q)
    {a p n : ℕ} (pa : p ≡ a [MOD span q]) (hn : n ≤ p) :
    row a l d (p-n) = -row a l d n := by
  rw [←row_eq nl pa hn,←row_eq nl pa (Nat.sub_le _ _),folded,folded,Nat.sub_sub_self hn,neg_sub]

#print axioms atom_seq
#print axioms reflected_step
#print axioms reads
#print axioms anti

end
end Proofs.Beal.VariableOrbitOddMomentCarry
