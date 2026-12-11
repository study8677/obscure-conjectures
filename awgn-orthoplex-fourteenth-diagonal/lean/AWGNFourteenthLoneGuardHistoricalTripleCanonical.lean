import AWGNFourteenthLoneGuardActivatedNormalThree
import AWGNFinitePositiveCircuitReindex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

def FirstMixedGuardFamilyPacketSeven.loneGuardThreeMacroCircuit {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : LowOneGuardInitialActivationSevenResidual B i j d P y} {I : Fin 2→Fin B.q}
    (R0 : FirstMixedGuardFamilyPacketSeven H I) : Prop :=
    let ρ := fun t=>H.stage.σ (R0.σ t)
    let C := fun u=>B.A (I u)
    let pc := fun u=>(P.cov (I u)).pk
    let UA := fun t=>coordinates (fun u=>Z (ρ t) (B.activatesOneSites i d u)) (H.stage.θ (R0.σ t))
    let UB := fun t u=>coordinates (fun a=>Z (ρ t) (C u a)) ((pc u).α (ρ t))
    let Raw : Nat→Fin ((2+f)+1)→Fin (n+7)→R := fun t=>Fin.cases (UA t) (Fin.addCases (UB t) (fun u=>Z (ρ t) (B.F u)))
    let xP := fun t=>orthogonalResidual (fun u=>P.W (ρ t) (R0.head.p u)) (R0.head.hp t) (UA t)
    let RP := fun t k=>orthogonalResidual (fun a=>P.W (ρ t) ((pc k).p a)) ((pc k).h (ρ t)) (UB t k)
    let Proj : Nat→Fin ((2+f)+1)→Fin (n+7)→R := fun t=>Fin.cases (xP t) (Fin.addCases (RP t) (fun u=>Z (ρ t) (B.F u)))
    let g : Fin ((2+f)+1)→R := Fin.cases R0.Ω (Fin.addCases (fun u=>(pc u).weight) (fun _ : Fin f=>1))
    let V : Fin ((2+f)+1)→Fin (n+7)→R := Fin.cases R0.x (Fin.addCases (fun u=>(pc u).val) y)
    ((∀ u v,u≠v→RelativeScoreTail (fun t=>dot (Raw t u) (Raw t v)) (fun t=>dot (Proj t u) (Proj t v)) K) ∧
      ∃ (J : Fin 3→Fin ((2+f)+1)) (c : Fin 3→R),
        Function.Injective J ∧ (∀ i,g (J i)=0) ∧
        (∀ i,0<c i) ∧ coordinates (fun i=>V (J i)) c=(fun _=>0) ∧
        (∀ j,CoordinateIndependent (fun i=>V (J (omitFamilyIndex j i)))) ∧
        (∀ j,(∀ i,J i≠j)→∀ i,dot (V (J i)) (V j)=0))

set_option maxHeartbeats 18000000 in
theorem FirstMixedGuardFamilyPacketSeven.lone_guard_historical_triple_canonical {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : LowOneGuardInitialActivationSevenResidual B i j d P y} {I : Fin 2→Fin B.q}
    (R0 : FirstMixedGuardFamilyPacketSeven H I) (tr : R0.loneGuardThreeMacroCircuit) :
    R0.Ω=0 ∧ (∀ i,(P.cov (I i)).pk.weight=0) ∧ (∀ i a,dot (P.cov (I i)).pk.val (y a)=0) ∧
    PositiveTripleCancellation R0.x (P.cov (I 0)).pk.val (P.cov (I 1)).pk.val ∧
    CoordinateIndependent (Fin.cases (P.cov (I 0)).pk.val (fun _ : Fin 1=>(P.cov (I 1)).pk.val)) := by
  classical
  obtain ⟨_rel,J,c,Ji,Jz,cp,cz,bas,outside⟩ := tr
  let p := fun k=>(P.cov (I k)).pk
  let G : Fin ((2+f)+1)→R := Fin.cases R0.Ω (Fin.addCases (fun k=>(p k).weight) (fun _ : Fin f=>(1:R)))
  let V : Fin ((2+f)+1)→Fin (n+7)→R := Fin.cases R0.x (Fin.addCases (fun k=>(p k).val) y)
  let site (u : Fin 3) : Fin ((2+f)+1) := Fin.cases (motive:=fun _=>Fin ((2+f)+1)) 0
    (fun u : Fin 2=>(Fin.castAdd f u).succ) u
  have sz u : G (J u)=0 := Jz u
  have site_out (k : Fin f) a : site a≠(Fin.natAdd 2 k).succ := by
    refine Fin.cases (motive:=fun a=>site a≠(Fin.natAdd 2 k).succ) ?_ ?_ a
    · exact Ne.symm (Fin.succ_ne_zero _)
    · intro u e
      have h := congrArg (fun w : Fin ((2+f)+1)=>w.val) e
      change u.val+1=2+k.val+1 at h
      have v:=u.isLt
      omega
  have av (u : Fin ((2+f)+1)) (uz : G u=0) : ∃ a,site a=u := by
    revert uz
    refine Fin.cases (motive:=fun u=>G u=0→∃ a,site a=u) (fun _=>⟨0,rfl⟩) ?_ u
    intro u
    refine Fin.addCases (motive:=fun u=>G u.succ=0→∃ a,site a=u.succ) (fun a _=>⟨a.succ,rfl⟩) ?_ u
    intro u w
    have zz : (1:R)=0 := by simpa only [G,Fin.cases_succ,Fin.addCases_right] using w
    grind only
  let re := fun u=>Classical.choose (av (J u) (sz u))
  have hh u : site (re u)=J u := Classical.choose_spec (av (J u) (sz u))
  have ri : Function.Injective re := fun a b eq=>Ji ((hh a).symm.trans ((congrArg site eq).trans (hh b)))
  have surj := fin_self_injection_surjective re ri
  let perm := fun u=>Classical.choose (surj u)
  have pm u : re (perm u)=u := Classical.choose_spec (surj u)
  have pi : Function.Injective perm := fun a b eq=>(pm a).symm.trans ((congrArg re eq).trans (pm b))
  have row u : J (perm u)=site u := (hh (perm u)).symm.trans (congrArg site (pm u))
  have h0 : R0.Ω=0 := by have e := sz (perm 0);rw [row] at e;exact e
  have pk0 a : (p a).weight=0 := by have e := sz (perm a.succ);rw [row] at e;simpa only [site,G,Fin.cases_succ,Fin.addCases_left] using e
  obtain ⟨c',cp',cz',bas'⟩ := positive_circuit_reindex (fun i=>V (J i)) c cp cz bas perm pi
  have q0 : V (J (perm 0))=R0.x := by rw [row];rfl
  have q1 : V (J (perm 1))=(p 0).val := by
    rw [row]
    simp only [site,show (1:Fin 3)=(0:Fin 2).succ from rfl,V,Fin.cases_succ,Fin.addCases_left]
  have q2 : V (J (perm 2))=(p 1).val := by
    rw [row]
    simp only [site,show (2:Fin 3)=(1:Fin 2).succ from rfl,V,Fin.cases_succ,Fin.addCases_left]
  have fz i a : dot (p i).val (y a)=0 := by
    have out u : J u≠(Fin.natAdd 2 a).succ := fun e=>site_out a (re u) ((hh u).trans e)
    have e := outside _ out (perm i.succ)
    rw [row] at e
    simpa only [V,site,Fin.cases_succ,Fin.addCases_left,Fin.addCases_right] using e
  refine ⟨h0,pk0,fz,⟨c' 0,c' 1,c' 2,cp' 0,cp' 1,cp' 2,?_⟩,?_⟩
  · intro a
    have eq := congrFun cz' a
    rw [awgn_coordinates_three,q0,q1,q2] at eq
    grind only
  · have eq : (fun u : Fin 2=>V (J (perm u.succ)))=Fin.cases (p 0).val (fun _ : Fin 1=>(p 1).val) := by
      funext u
      refine Fin.cases (motive:=fun u=>V (J (perm u.succ))=Fin.cases
        (motive:=fun _=>Fin (n+7)→R) (p 0).val (fun _ : Fin 1=>(p 1).val) u) q1 ?_ u
      intro a
      rw [Subsingleton.elim a (0:Fin 1)]
      exact q2
    exact eq ▸ bas'

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
