module

public import Proofs.Beal.VariableOrbitRayReciprocity
public import Proofs.Beal.VariableOrbitRayTraceRow
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings

/-! # Specialize principal reciprocity to the split and trace rows -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayLinux
open NumberField
open VariableOrbitRayReciprocity (Principal)

variable (recip : Principal)
include recip

/-- The split row has one index for each nonzero residue modulo p. -/
theorem split (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] :
    VariableOrbitRayPrincipal.Principal p E := by
  intro L _ _ _ _ _ v w x nx unram inj lies supp
  exact recip v w x nx unram inj lies supp

/-- The trace row has one index for each selected prime. -/
theorem trace (p n : ℕ) (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] :
    VariableOrbitRayTraceRow.Principal p n E := by
  intro L _ _ _ _ _ v w x nx unram inj lies supp
  exact recip v w x nx unram inj lies supp

theorem split_cyclotomic (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [NumberField E]
    {N : ℕ} [IsCyclotomicExtension {N} ℚ E] (hn : 2<N) :
    VariableOrbitRayPrincipal.Principal p E := by
  let _ : NeZero N := ⟨(Nat.zero_lt_of_lt hn).ne'⟩
  let _ := IsCyclotomicExtension.Rat.isTotallyComplex E hn
  exact split recip p E

theorem trace_cyclotomic (p n : ℕ) (E : Type) [Field E] [NumberField E]
    {N : ℕ} [IsCyclotomicExtension {N} ℚ E] (hn : 2<N) :
    VariableOrbitRayTraceRow.Principal p n E := by
  let _ : NeZero N := ⟨(Nat.zero_lt_of_lt hn).ne'⟩
  let _ := IsCyclotomicExtension.Rat.isTotallyComplex E hn
  exact trace recip p n E

theorem split_pq (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E] :
    VariableOrbitRayPrincipal.Principal p E :=
  split_cyclotomic recip p E (lt_of_lt_of_le (by decide : 2<2*2)
    (Nat.mul_le_mul hp.out.two_le hq.out.two_le))

theorem trace_pq (p q n : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E] :
    VariableOrbitRayTraceRow.Principal p n E :=
  trace_cyclotomic recip p n E (lt_of_lt_of_le (by decide : 2<2*2)
    (Nat.mul_le_mul hp.out.two_le hq.out.two_le))

#print axioms split
#print axioms trace
#print axioms split_cyclotomic
#print axioms trace_cyclotomic
#print axioms split_pq
#print axioms trace_pq

end Proofs.Beal.VariableOrbitRayLinux
