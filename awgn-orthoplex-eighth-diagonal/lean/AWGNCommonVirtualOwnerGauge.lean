import AWGNPhysicalVirtualOwnerProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (div_mul_cancel mul_pos)

private theorem gauge_cancel_one (w η c m : R) (wp : 0<w) (ep : 0<η) (cp : 0<c)
    (E : m=η*w*c) : w/m=(1/η)*(1/c) := by
  have I := div_mul_cancel (a:=1) (show η≠0 by grind only)
  have J := div_mul_cancel (a:=1) (show c≠0 by grind only)
  have mp : 0<m := E ▸ (by exact mul_pos (mul_pos ep wp) cp)
  have K := div_mul_cancel (a:=w) (show m≠0 by grind only)
  have Z := div_mul_cancel (a:=1) (show m≠0 by grind only)
  have M : ((1/η)*(1/c))*m=w := by rw [E];grind only
  have P := congrArg (fun x:R=>x*(1/m)) M
  grind only

private theorem gauge_cancel_pair (w v η a b m j : R) (wp : 0<w) (vp : 0<v) (ep : 0<η)
    (ap : 0<a) (_bp : 0<b) (E : m=η*w*a) (T : j=η*v*b) :
    w*(j/m)/v=b*(1/a) := by
  have I := gauge_cancel_one w η a m wp ep ap E
  have K := div_mul_cancel (a:=1) (show η≠0 by grind only)
  have mp : 0<m := by rw [E];exact mul_pos (mul_pos ep wp) ap
  have M := div_mul_cancel (a:=j) (show m≠0 by grind only)
  have L := div_mul_cancel (a:=w) (show m≠0 by grind only)
  have N := div_mul_cancel (a:=1) (show m≠0 by grind only)
  have V := div_mul_cancel (a:=1) (show v≠0 by grind only)
  have W := div_mul_cancel (a:=w*(j/m)) (show v≠0 by grind only)
  grind only

/-- Unified mass-rate bookkeeping, with any number of singleton virtual owner groups. -/
theorem common_virtual_owner_gauge_limits {b : Nat}
    (w lam rel : Nat→Fin b→R) (η : Nat→R) (r : Fin b→R)
    (wp : ∀ t i,0<w t i) (ηp : ∀ t,0<η t)
    (relp : ∀ t i,0<rel t i) (rp : ∀ i,0<r i)
    (eq : ∀ t i,lam t i=η t*w t i*rel t i)
    (ηL : RealConverges (fun t=>1/η t) 0)
    (relL : ∀ i,RealConverges (fun t=>rel t i) (r i)) :
    (∀ i,RealConverges (fun t=>w t i/lam t i) 0) ∧
    (∀ i j,RealConverges (fun t=>w t i*(lam t j/lam t i)/w t j) (r j*(1/r i))) := by
  have inv i := convergent_inverse_of_positive_limit (fun t=>rel t i) (r i) (rp i) (relL i)
  constructor
  · intro i
    have H := limit_mul _ _ _ _ ηL (inv i)
    rw [AwgnFieldToolkit.zero_mul] at H
    have E : (fun t=>w t i/lam t i)=(fun t=>(1/η t)*(1/rel t i)) :=
      funext (fun t=>gauge_cancel_one _ _ _ _ (wp t i) (ηp t) (relp t i) (eq t i))
    rwa [E]
  · intro i j
    have H := limit_mul _ _ _ _ (relL j) (inv i)
    have E : (fun t=>w t i*(lam t j/lam t i)/w t j)=(fun t=>rel t j*(1/rel t i)) :=
      funext (fun t=>gauge_cancel_pair _ _ _ _ _ _ _ (wp t i) (wp t j) (ηp t)
        (relp t i) (relp t j) (eq t i) (eq t j))
    rwa [E]

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
