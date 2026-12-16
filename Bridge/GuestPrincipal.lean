module

public import Proofs.Beal.VariableOrbitRayReciprocity
import Bridge.NyllPrincipal

public section

theorem guestPrincipal : Proofs.Beal.VariableOrbitRayReciprocity.Principal := by
  intro E L _ _ _ _ _ _ _ _ I _ v w x nx unram inj lies supp
  exact NyllPrincipal.integral v w x nx unram inj lies supp

#print axioms guestPrincipal
