import AWGNSixteenthTwoHistoryPlaneFreshPairStep
import AWGNSixteenthTwoHistoryPlaneSinglePair

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

variable {m n f h : Nat} {base : List (CentroidBlock m)}
  {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+8)→R}
  {B : LowFamilyLabelsAnyResidual (n:=n) (f:=f) (zdim:=8) base ω v h}
  {Z : Nat→CentroidBlock m→Fin (n+8)→R} {s : Nat→R} {K : R}
  {P : VariableSimplexFrameAnyResidual (n:=n) (zdim:=8) (fun D=>D∈base) Z s K B.A ω v B.l}
  {y : Fin f→Fin (n+8)→R} {q d : Nat} {C : Fin q→Fin B.q} {D₀ : Fin d→Fin B.b}

set_option maxHeartbeats 24000000 in
theorem TwoHistoryPlanePacket.disjoint_rank_one_pair_reduction_eight
    (J : TwoHistoryPlanePacket P (y:=y) C D₀)
    (rank : J.circuit.a=1)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (yl : ∀ i a,RealConverges (fun t=>Z t (B.F i) a) (y i a))
    (h₀ : ∀ i,(J.circuit.toRankOne rank).I i≠Fin.castAdd (d+f) 0)
    (h₁ : ∀ i,(J.circuit.toRankOne rank).I i≠Fin.castAdd (d+f) (Fin.succ (0 : Fin (q+1)))) :
    (∃ a,Nonempty (DependentSizedSubtargetWitness a (fun D=>D∈base) Z B.F ((q+d)+f))) ∨
    ∃ ρ : Nat→Nat,∃ rs : AwgnBisection.StrictSteps ρ,∃ r d',
      ∃ (U : Fin r→Fin q) (U' : Fin d'→Fin d),r+d'+2=q+d ∧ Nonempty
        (D16ThreeHistoryResidualLinePacket (P.rebase ρ rs) y (C ∘ U) (D₀ ∘ U')) := by
  let cover (i : Fin q) : Fin (((q+1)+1)+(d+f)) := Fin.castAdd (d+f) i.succ.succ
  let raw (i : Fin d) : Fin (((q+1)+1)+(d+f)) := Fin.natAdd ((q+1)+1) (Fin.castAdd f i)
  let baseF (i : Fin f) : Fin (((q+1)+1)+(d+f)) := Fin.natAdd ((q+1)+1) (Fin.natAdd d i)
  let route : Fin (q+d)→Fin (((q+1)+1)+(d+f)) := Fin.addCases cover raw
  have rC i : route (Fin.castAdd d i)=cover i := Fin.addCases_left i
  have rD i : route (Fin.natAdd q i)=raw i := Fin.addCases_right i
  have rv i : (route i).val=i.val+1+1 := Fin.addCases (motive:=fun i=>(route i).val=i.val+1+1)
    (fun i=>by rw [rC];rfl) (fun i=>by rw [rD];change q+1+1+i.val=q+i.val+1+1;omega) i
  have ri : Function.Injective route := fun i j e=>Fin.ext (by
    have h:=congrArg Fin.val e;rw [rv,rv] at h;omega)
  have take i : ∃ k,(J.circuit.toRankOne rank).I i=route k := by
    have h := J.head_cover_or_raw (Fin.cast (congrArg (fun a=>a+1) rank.symm) i)
    rw [←J.circuit.toRankOne_indices rank i] at h
    rcases h with e|e|⟨k,e⟩|⟨k,e⟩
    · exact (h₀ i e).elim
    · exact (h₁ i e).elim
    · exact ⟨Fin.castAdd d k,e.trans (rC k).symm⟩
    · exact ⟨Fin.natAdd q k,e.trans (rD k).symm⟩
  obtain ⟨S,hS⟩ := disjoint_plane_pair_selection_eight (P:=P) (y:=y) (J.circuit.toRankOne rank) J.Ci J.Di cover raw baseF route ri rC rD
    (by intro i;simp only [cover,Fin.addCases_left,Fin.cases_succ])
    (by intro i;simp only [raw,Fin.addCases_right,Fin.addCases_left])
    (by intro i;simp only [baseF,Fin.addCases_right])
    (by intro i;simp only [cover,Fin.addCases_left,Fin.cases_succ])
    (by intro i;simp only [raw,Fin.addCases_right,Fin.addCases_left])
    (by intro i;simp only [baseF,Fin.addCases_right])
    take
  have siteEq {l l' : Fin (B.q+B.b)} (e : l=l') (u : Fin (B.compactRank l+1)) :
      B.compactSites l u=B.compactSites l' (cast (congrArg (fun x=>Fin (B.compactRank x+1)) e) u) := by
    subst l';rfl
  have sc {z : Nat} (M : Fin z→CentroidBlock m) (a : Fin z) (ca : ∀ k u,B.A (C k) u≠M a)
      (da : ∀ k,B.D (D₀ k)≠M a) i u : B.compactSites (S.I i) u≠M a := by
    rcases S.role i with ⟨k,e⟩|⟨k,e⟩
    · rw [siteEq e u]
      obtain ⟨j,h⟩ := B.compactCoverSiteAllEight (C k) (cast (congrArg (fun x=>Fin (B.compactRank x+1)) e) u)
      rw [h]
      exact ca k j
    · rw [siteEq e u,B.compactRawSiteAllEight]
      exact da k
  have pn i : dot (J.N i) (B.compactHeadsEight P (S.I 1))=0 := by
    rcases S.role 1 with ⟨k,e⟩|⟨k,e⟩
    · rw [e,LowFamilyLabelsAnyResidual.compactHeadsEight,Fin.addCases_left];exact J.nc k i
    · rw [e,LowFamilyLabelsAnyResidual.compactHeadsEight,Fin.addCases_right];exact J.nd k i
  have px : dot (B.compactHeadsEight P (S.I 1)) J.X.val=0 := by
    rw [hS]
    simpa only [Fin.addCases_left,Fin.cases_zero] using (J.circuit.toRankOne rank).cross _ h₀ 1

  have py : dot (B.compactHeadsEight P (S.I 1)) J.Y.val=0 := by
    rw [hS]
    simpa only [Fin.addCases_left,Fin.cases_succ,Fin.cases_zero] using (J.circuit.toRankOne rank).cross _ h₁ 1
  rcases J.activate_disjoint_rank_one_pair_eight K0 sp yl S.I S.Ii S.role S.iz S.β S.bp S.bal
    (fun i u a=>sc J.A a (fun k u=>J.ca k u a) (fun k=>J.da k a) i u)
    (fun i u a=>sc J.D a (fun k u=>J.cd k u a) (fun k=>J.dd k a) i u)
    pn px py S.U S.Ui S.keep S.co S.cy S.D S.Di S.keepRaw S.dr with w|⟨ρ,rs,w⟩
  · have e : (S.r+S.e+2)+f=(q+d)+f := by rw [S.size]
    exact Or.inl ⟨_,e ▸ w⟩
  · exact Or.inr ⟨ρ,rs,S.r,S.e,S.U,S.D,S.size,w⟩

theorem TwoHistoryPlanePacket.exact_or_three_history_line_eight
    (J : TwoHistoryPlanePacket P (y:=y) C D₀)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (yl : ∀ i a,RealConverges (fun t=>Z t (B.F i) a) (y i a)) :
    (∃ a,Nonempty (DependentSizedSubtargetWitness a (fun D=>D∈base) Z B.F ((q+d)+f))) ∨
    ∃ ρ : Nat→Nat,∃ rs : AwgnBisection.StrictSteps ρ,∃ r d',
      ∃ (U : Fin r→Fin q) (U' : Fin d'→Fin d),r+d'+2=q+d ∧ Nonempty
        (D16ThreeHistoryResidualLinePacket (P.rebase ρ rs) y (C ∘ U) (D₀ ∘ U')) := by
  have lo := J.circuit.lo
  have hi := J.circuit.hi
  by_cases r : J.circuit.a=1
  · by_cases h₀ : ∃ i,(J.circuit.toRankOne r).I i=Fin.castAdd (d+f) 0
    · by_cases h₁ : ∃ i,(J.circuit.toRankOne r).I i=Fin.castAdd (d+f) (Fin.succ (0 : Fin (q+1)))
      · exact Or.inl (J.opposed_rank_one_histories_complete_eight K0 r sp yl h₀ h₁)
      · exact Or.inl (J.first_rank_one_pair_eight K0 sp yl r h₀ (fun i e=>h₁ ⟨i,e⟩))
    · by_cases h₁ : ∃ i,(J.circuit.toRankOne r).I i=Fin.castAdd (d+f) (Fin.succ (0 : Fin (q+1)))
      · exact Or.inl (J.second_rank_one_pair_eight K0 sp yl r h₁ (fun i e=>h₀ ⟨i,e⟩))
      · exact J.disjoint_rank_one_pair_reduction_eight r K0 sp yl (fun i e=>h₀ ⟨i,e⟩) (fun i e=>h₁ ⟨i,e⟩)
  · exact Or.inl (J.triangle_exact_eight K0 sp yl (by omega))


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
