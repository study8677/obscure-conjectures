import AWGNFourteenthAfterThreeGuardInitialHeightSeven
import AWGNFourteenthLowSomeGuardsInitialActivation
import AWGNFinitePositiveCircuitReindex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)

set_option maxHeartbeats 5000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.four_proper_support_to_activated_family {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hb : B.b=4)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (H : ∃ (i j : Fin B.q) (u : Fin B.b→R),i≠j ∧ (P.cov i).pk.weight=0 ∧
      (∀ k,0≤u k) ∧ (∃ k,0<u k) ∧ (∃ k,u k=0) ∧
      (P.cov i).pk.val=(fun p=> -(coordinates (fun k=>v (B.D k)) u p)) ∧
      (∀ k,0<u k→dot (v (B.D k)) (P.cov j).pk.val=0) ∧
      (∀ k,0<u k→∀ f,dot (v (B.D k)) (y f)=0) ∧
      (∀ k j,0<u k→u j=0→dot (v (B.D k)) (v (B.D j))=0)) :
    ∃ (c : Nat) (i j : Fin B.q) (d : Fin c→Fin B.b) (l : Fin (4-c)→Fin B.b) (u : Fin c→R),
      (c=1 ∨ c=2 ∨ c=3) ∧ i≠j ∧ Function.Injective d ∧ Function.Injective l ∧
      (∀ k a,d k≠l a) ∧ (∀ k a,dot (v (B.D (d k))) (v (B.D (l a)))=0) ∧
      (P.cov i).pk.weight=0 ∧ (∀ k,0<u k) ∧
      (P.cov i).pk.val=(fun p=> -(coordinates (fun k=>v (B.D (d k))) u p)) ∧
      Nonempty (LowSomeGuardsInitialActivationSevenResidual B i j d P y) := by
  classical
  obtain ⟨i,j,u,ij,iz,u0,up,uz,anti,oj,oy,od⟩ := H
  obtain ⟨g,e,ge,gp,d,l,di,li,dp,lz,sep,eq⟩ :=
    finite_guard_support_partition (fun k=>v (B.D k)) u u0 up
  have ep : 0<e := by
    by_cases ez : e=0
    · subst e
      have g4 : g=4 := by omega
      subst g
      let J : Fin B.b→Fin B.b := fun k=>d (Fin.cast hb k)
      have Ji : Function.Injective J := fun a b eq=>Fin.ext (congrArg (fun z : Fin 4=>z.val) (di eq))
      obtain ⟨k,kz⟩ := uz
      obtain ⟨j,jk⟩ := fin_self_injection_surjective J Ji k
      have hp := dp (Fin.cast hb j)
      change 0<u (J j) at hp
      rw [jk,kz] at hp
      grind only
    · omega
  have ek : e=4-g := by omega
  subst e
  have ant : (P.cov i).pk.val=(fun p=> -(coordinates (fun k=>v (B.D (d k))) (fun k=>u (d k)) p)) := by
    simpa only [eq] using anti
  obtain ⟨stage⟩ := B.low_some_guards_initial_activation i j ij d di P iz _ dp ant
    (fun a=>oj (d a) (dp a)) K0 sp y yl (fun a=>oy (d a) (dp a))
  exact ⟨g,i,j,d,l,_,by omega,ij,di,li,sep,(fun k a=>od (d k) (l a) (dp k) (lz a)),iz,dp,ant,⟨stage⟩⟩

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
