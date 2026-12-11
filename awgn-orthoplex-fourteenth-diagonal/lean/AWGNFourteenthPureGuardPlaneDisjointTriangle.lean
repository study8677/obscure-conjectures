import AWGNFourteenthRankThreeOneCoverTwoGuardsThenDisjointPurePair

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates)

set_option maxHeartbeats 13000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.pure_guard_plane_disjoint_triangle
    {m n f h : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k : Fin B.q) (ij : i≠j) (ki : k≠i) (kj : k≠j)
    (d : Fin B.b) (G : Fin 2→Fin B.b) (Gi : Function.Injective G) (gd : ∀ a,G a≠d)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ a b,RealConverges (fun t=>Z t (B.F a) b) (y a b))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : (B.k i+B.k j)+B.k k=3)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (rp : 0<r) (rel : ∀ a,(P.cov i).pk.val a+r*(P.cov j).pk.val a=0)
    (qg : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0)
    (gg : ∀ a,dot (v (B.D d)) (v (B.D (G a)))=0)
    (yz : ∀ a,y a=(fun _=>0))
    (kz : (P.cov k).pk.weight=0)
    (u : Fin 2→R) (up : ∀ a,0<u a)
    (ab : (P.cov k).pk.val=(fun a=> -(coordinates (fun t=>v (B.D (G t))) u a))) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  have gj a : dot (v (B.D (G a))) (P.cov j).pk.val=0 :=
    (dot_comm _ _).trans (qg (G a))
  have gi a : dot (v (B.D (G a))) (P.cov i).pk.val=0 := by
    have q := congrArg (dot (v (B.D (G a)))) (funext (fun t=>awgn_add_eq_zero_negative _ _ (rel t)))
    have h : (fun t=> -(r*(P.cov j).pk.val t)) = (fun t=> (-r)*(P.cov j).pk.val t) :=
      funext (fun t=>by grind only)
    rw [h,dot_scale_right_real,gj,AwgnFieldToolkit.mul_zero] at q
    exact q
  have gy a b : dot (v (B.D (G a))) (y b)=0 := by
    rw [yz];exact AwgnFieldProjection.dot_zero_right _
  obtain ⟨H⟩ := B.low_some_guards_initial_activation k i ki G Gi P kz u up ab gi K0 sp y yl gy
  obtain ⟨σ,ss,⟨X⟩⟩ := H.stage.compactOn_some P.WL H.mem H.inj sp ω v P.iw P.iv
  exact B.rank_three_one_cover_two_guards_then_disjoint_pure_pair k i i j ki kj ij G Gi d gd P y yl H
    K0 sp (by omega) σ ss X kz u up ab (fun a=>(dot_comm _ _).trans (gg a)) gi gj gy iz jz r rp rel (qg d)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
