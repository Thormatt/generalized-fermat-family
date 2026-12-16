module

public import Proofs.Beal.VariableOrbitBridgeDivisors
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-! # Counting product collisions by the two integer differences

For ab ≡ uv mod q we keep the signed quotient of ab−uv by q.
Once this quotient, the sum difference and a are fixed, the possibilities
for u−a are signed divisors of a single translated product.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgeCollisions
open Finset
set_option maxHeartbeats 1300000

abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)

def gap (x : Quad) : ℤ := (x.1.1:ℤ)*x.1.2 - (x.2.1:ℤ)*x.2.2
def delta (x : Quad) : ℤ := (x.1.1:ℤ) + x.1.2 - ((x.2.1:ℤ) + x.2.2)
def step (q : ℕ) (x : Quad) : ℤ := gap x / q
def diff (x : Quad) : ℤ := (x.2.1:ℤ) - x.1.1
def prod (x : Quad) : ℤ := diff x * ((x.2.2:ℤ) - x.1.1)

theorem identity (x : Quad) : prod x = (x.1.1:ℤ)*delta x - gap x := by
  unfold prod diff delta gap
  ring

variable {q X Y V : ℕ} {S : Finset ℕ}
local notation "F" => ZMod q

def collisions (q : ℕ) (S : Finset ℕ) : Finset Quad :=
  ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun x =>
    (x.1.1:ZMod q)*x.1.2 = (x.2.1:ZMod q)*x.2.2

theorem members {x : Quad} (hx : x ∈ collisions q S) :
    x.1.1 ∈ S ∧ x.1.2 ∈ S ∧ x.2.1 ∈ S ∧ x.2.2 ∈ S ∧
      (x.1.1:F)*x.1.2 = (x.2.1:F)*x.2.2 := by
  simpa only [collisions, mem_filter, mem_product, and_assoc] using hx

theorem quotient {x : Quad} (hx : x ∈ collisions q S) : (q:ℤ) * step q x = gap x := by
  apply Int.mul_ediv_cancel'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, gap, Int.cast_sub, Int.cast_mul, Int.cast_mul]
  simp only [Int.cast_natCast, sub_eq_zero]
  exact (members hx).2.2.2.2

/-- Cauchy applied to the multiplicities of product residues. -/
theorem lower (S : Finset ℕ) (q : ℕ) [NeZero q] :
    S.card^4 ≤ q * (collisions q S).card := by
  let f (x : ℕ × ℕ) : ZMod q := x.1*x.2
  let A i := (S ×ˢ S).filter fun x => f x = i
  have total : ∑ i, (A i).card = S.card*S.card :=
    (card_eq_sum_card_fiberwise (f:=f) (s:=S ×ˢ S) (t:=univ)
      (fun _ _ => mem_univ _)).symm.trans (card_product _ _)
  have row (i : ZMod q) : (collisions q S).filter (fun x => f x.1 = i) = A i ×ˢ A i := by
    ext x
    simp only [collisions, mem_filter, mem_product, A, f]
    grind
  have count : (collisions q S).card = ∑ i, (A i).card^2 := by
    rw [card_eq_sum_card_fiberwise (f:=fun x : Quad => f x.1) (t:=univ)
      (fun _ _ => mem_univ _)]
    exact sum_congr rfl fun i _ => by rw [row,card_product,sq]
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : ZMod q => (1:ℕ)) (fun i => (A i).card)
  simp only [one_mul, total, one_pow, sum_const, card_univ, ZMod.card, smul_eq_mul, mul_one] at cs
  rw [count, show S.card^4 = (S.card*S.card)^2 by ring]
  exact cs

private theorem same (prime : ∀ a ∈ S, a.Prime) :
    #{x ∈ collisions q S | gap x = 0} ≤ 2*S.card^2 := by
  let A := S ×ˢ S
  let U := A.image fun x => (x,x)
  let V := A.image fun x => (x,x.swap)
  have sub : {x ∈ collisions q S | gap x = 0} ⊆ U ∪ V := by
    rintro ⟨⟨a,b⟩,u,v⟩ hx
    obtain ⟨h,e⟩ := mem_filter.mp hx
    obtain ⟨ha,hb,hu,hv,_⟩ := members h
    have ab : a*b = u*v := by
      unfold gap at e
      exact_mod_cast sub_eq_zero.mp e
    have pa := prime a ha
    have mem : (a,b) ∈ A := mem_product.mpr ⟨ha,hb⟩
    rcases pa.dvd_mul.mp (show a ∣ u*v by rw [←ab]; exact dvd_mul_right _ _) with h|h
    · have au := (Nat.prime_dvd_prime_iff_eq pa (prime u hu)).mp h
      subst u
      have bv := Nat.eq_of_mul_eq_mul_left pa.pos ab
      subst v
      exact mem_union_left _ (mem_image_of_mem (fun x => (x,x)) mem)
    · have av := (Nat.prime_dvd_prime_iff_eq pa (prime v hv)).mp h
      subst v
      rw [mul_comm u] at ab
      have bu := Nat.eq_of_mul_eq_mul_left pa.pos ab
      subst u
      exact mem_union_right _ (mem_image_of_mem (fun x : ℕ × ℕ => (x,x.swap)) mem)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add (card_image_le (s:=A)) (card_image_le (s:=A))).trans ?_
  rw [show A=S ×ˢ S by rfl, card_product, sq, two_mul]

/-- Bound one fiber by sending a collision to the sign and magnitude of u−a. -/
private theorem fiber (T : Finset Quad)
    (valid : ∀ x ∈ T, prod x ≠ 0 ∧ (prod x).natAbs ≤ X^2)
    (fixed : ∀ x ∈ T, ∀ y ∈ T, x.1.1 = y.1.1 ∧ prod x = prod y ∧ delta x = delta y)
    (divisors : ∀ n : ℕ, 0 < n → n ≤ X^2 → n.divisors.card ≤ V) :
    T.card ≤ 2*V := by
  rcases eq_empty_or_nonempty T with rfl|⟨z,hz⟩
  · simp
  let n := (prod z).natAbs
  have nz : 0 < n := Int.natAbs_pos.mpr (valid z hz).1
  let code (x : Quad) := (decide (diff x < 0), (diff x).natAbs)
  have maps : (T : Set Quad).MapsTo code ((univ : Finset Bool) ×ˢ n.divisors : Finset _) := by
    intro x hx
    refine mem_product.mpr ⟨mem_univ _, Nat.mem_divisors.mpr ⟨?_,nz.ne'⟩⟩
    change (diff x).natAbs ∣ (prod z).natAbs
    rw [← (fixed x hx z hz).2.1]
    exact Int.natAbs_dvd_natAbs.mpr (dvd_mul_right _ _)
  have inj : Set.InjOn code T := by
    intro x hx y hy eq
    obtain ⟨ha,hp,hd⟩ := fixed x hx y hy
    have hu : diff x = diff y := by
      simp only [code, Prod.mk.injEq, decide_eq_decide] at eq
      omega
    have ne : diff y ≠ 0 := left_ne_zero_of_mul (valid y hy).1
    unfold prod at hp
    rw [hu] at hp
    have hv := mul_left_cancel₀ ne hp
    unfold diff at hu
    unfold delta at hd
    exact Prod.ext (Prod.ext ha (by omega)) (Prod.ext (by omega) (by omega))
  refine (card_le_card_of_injOn code maps inj).trans ?_
  rw [card_product, card_univ, Fintype.card_bool]
  exact Nat.mul_le_mul_left _ (divisors n nz (valid z hz).2)

theorem step_size (pos : 0 < q) (height : X^2 ≤ q*Y)
    (bounds : ∀ a ∈ S, a ≤ X) {x : Quad} (hx : x ∈ collisions q S) :
    (step q x).natAbs ≤ Y := by
  obtain ⟨ha,hb,hu,hv,_⟩ := members hx
  have ab : x.1.1*x.1.2 ≤ q*Y := (Nat.mul_le_mul (bounds _ ha) (bounds _ hb)).trans
    (by rw [←sq]; exact height)
  have uv : x.2.1*x.2.2 ≤ q*Y := (Nat.mul_le_mul (bounds _ hu) (bounds _ hv)).trans
    (by rw [←sq]; exact height)
  apply Nat.le_of_mul_le_mul_left _ pos
  nth_rw 1 [← Int.natAbs_natCast q]
  rw [← Int.natAbs_mul, quotient hx, gap,
    ← Nat.cast_mul, ← Nat.cast_mul]
  omega

/-- The exceptional product coincidences and the nonzero quotient fibers. -/
theorem upper (pos : 0 < q) (prime : ∀ a ∈ S, a.Prime) (bounds : ∀ a ∈ S, a ≤ X)
    (height : X^2 ≤ q*Y)
    (divisors : ∀ n : ℕ, 0 < n → n ≤ X^2 → n.divisors.card ≤ V)
    (nz : ∀ x ∈ collisions q S, gap x ≠ 0 → prod x ≠ 0)
    (rigid : ∀ x ∈ collisions q S, gap x ≠ 0 → ∀ y ∈ collisions q S,
      step q x = step q y → delta x = delta y) :
    (collisions q S).card ≤ 2*S.card^2 + S.card*(2*Y+1)*(2*V) := by
  rw [← card_filter_add_card_filter_not (s:=collisions q S) (fun x => gap x = 0)]
  refine Nat.add_le_add (same prime) ?_
  let T := (collisions q S).filter fun x => gap x ≠ 0
  let I := Icc (-(Y:ℤ)) (Y:ℤ)
  let label (x : Quad) := (x.1.1, step q x)
  have maps : (T : Set Quad).MapsTo label (S ×ˢ I : Finset _) := by
    intro x hx
    obtain ⟨h,_⟩ := mem_filter.mp hx
    have le := step_size pos height bounds h
    refine mem_product.mpr ⟨(members h).1, mem_Icc.mpr ?_⟩
    change -(Y:ℤ) ≤ step q x ∧ step q x ≤ (Y:ℤ)
    omega
  have row (i : ℕ × ℤ) : #{x ∈ T | label x = i} ≤ 2*V := by
    refine fiber _ ?_ ?_ divisors
    · intro x hx
      obtain ⟨⟨h,e⟩,_⟩ := (show (x ∈ collisions q S ∧ gap x ≠ 0) ∧ label x = i by
        simpa only [T, mem_filter] using hx)
      obtain ⟨ha,_,hu,hv,_⟩ := members h
      have a := bounds _ ha
      have u := bounds _ hu
      have v := bounds _ hv
      refine ⟨nz x h e, ?_⟩
      rw [prod, diff, Int.natAbs_mul, sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    · intro x hx y hy
      obtain ⟨hx,ex⟩ := mem_filter.mp hx
      obtain ⟨hy,ey⟩ := mem_filter.mp hy
      obtain ⟨h,e⟩ := mem_filter.mp hx
      obtain ⟨g,_⟩ := mem_filter.mp hy
      have eq := ex.trans ey.symm
      dsimp only [label] at eq
      obtain ⟨ha,hs⟩ := Prod.mk.inj eq
      have hd := rigid x h e y g hs
      refine ⟨ha,?_,hd⟩
      rw [identity, identity, ← quotient h, ← quotient g, ha, hs, hd]
  change T.card ≤ _
  rw [card_eq_sum_card_fiberwise maps]
  refine (sum_le_sum fun i _ => row i).trans ?_
  rw [sum_const, smul_eq_mul, card_product]
  have cardI : I.card = 2*Y+1 := by rw [Int.card_Icc]; omega
  rw [cardI]

#print axioms lower
#print axioms upper
end Proofs.Beal.VariableOrbitBridgeCollisions
