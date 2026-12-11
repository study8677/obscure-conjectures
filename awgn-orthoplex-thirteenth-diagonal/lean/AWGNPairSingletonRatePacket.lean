import AWGNCorrectedMergeRatePacket

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (div_mul_cancel le_of_lt)

theorem corrected_pair_singleton_rates {a : Nat}
    (s w z lam mu D PA Ns LA : Nat→R) (α : Nat→Fin a→R) (i0 : Fin a)
    (c g : R) (cp : 0<c) (gp : 0<g)
    (s0 : ∀ t,0≤s t) (wp : ∀ t,0<w t) (zp : ∀ t,0<z t)
    (lp : ∀ t,0<lam t) (mp : ∀ t,0<mu t) (one : ∀ t,lam t+mu t=1)
    (pa : ∀ t,0<PA t) (pn : ∀ t,0<Ns t)
    (αp : ∀ t i,0<α t i) (α1 : ∀ t,α t i0≤1)
    (sL : RealConverges s 0) (wL : RealConverges w 0) (zL : RealConverges z 0)
    (spl : RealConverges (fun t=>s t*PA t) 0) (snl : RealConverges (fun t=>s t*Ns t) 0)
    (al : RealConverges (fun t=>s t*s t*LA t*PA t) 0)
    (invA : RealConverges (fun t=>1/(w t*PA t)) 0)
    (mass : ∀ t,z t*Ns t=1)
    (atL : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0)
    (rl : RealConverges (fun t=>w t*(mu t/lam t)/z t) c)
    (dl : RealConverges (fun t=>w t*z t*D t) g) :
    (∃ J,∀ t,J≤t→0<D t) ∧
    (∀ i,RealConverges (fun t=>(mu t/lam t)*(s t*s t*D t/(α t i*α t i))) 0) ∧
    RealConverges (fun t=>(lam t/mu t)*(s t*s t*D t)) 0 ∧
    RealConverges (fun t=>s t*s t*s t*s t*D t*(mu t*LA t+lam t*Ns t)) 0 := by
  let β : Nat→Fin 1→R := fun _ _=>1
  have bp : ∀ t j,0<β t j := fun _ _=>by dsimp [β];grind only
  have sw := dual_pair_macro_s_rate i0 s w α s0 wp (fun t=>αp t i0) α1 (atL i0)
  have sz : RealConverges (fun t=>s t/z t) 0 := by
    have eq : (fun t=>s t*Ns t)=(fun t=>s t/z t) := funext (fun t=>by
      have J:=mass t
      have F:=div_mul_cancel (a:=s t) (show z t≠0 by have H:=zp t;grind only)
      grind only)
    rwa [←eq]
  have invB : RealConverges (fun t=>1/(z t*Ns t)) 1 := by
    have eq : (fun t=>1/(z t*Ns t))=(fun _=>(1:R)) := funext (fun t=>by rw [mass];grind only)
    rw [eq];exact limit_const 1
  have bl : RealConverges (fun t=>s t*s t*Ns t*Ns t) 0 := by
    have H := limit_mul _ _ _ _ snl snl
    have Eq : (fun t=>s t*Ns t*(s t*Ns t))=(fun t=>s t*s t*Ns t*Ns t) := funext (fun t=>by grind only)
    rwa [Eq,AwgnFieldToolkit.zero_mul] at H
  have btL j : RealConverges (fun t=>s t/(z t*β t j)) 0 := by
    simpa only [β,Lean.Grind.Semiring.mul_one] using sz
  obtain ⟨pos,Ca,Cb,free⟩ := corrected_merge_rate_packet s w z lam mu D PA Ns LA Ns α β c g 0 1
    cp gp wp zp lp mp one pa pn αp bp sL wL zL spl snl al bl invA invB sw sz atL btL rl dl
  refine ⟨pos,Ca,?_,free⟩
  have F := Cb 0
  have eq : (fun t=>(lam t/mu t)*(s t*s t*D t/(β t 0*β t 0)))=
      (fun t=>(lam t/mu t)*(s t*s t*D t)) := funext (fun t=>by dsimp [β];grind only)
  rwa [eq] at F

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
