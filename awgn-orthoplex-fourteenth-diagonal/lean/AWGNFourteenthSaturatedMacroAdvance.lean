import AWGNFourteenthSaturatedMacroOriginal

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

section
variable {m n f h : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
  {v : CentroidBlock m→Fin (n+7)→R} (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
  {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
  (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)

set_option maxHeartbeats 17000000 in
theorem SaturatedMacroAt.selected_cross {τ : Nat→Nat} (M : SaturatedMacroAt B P τ)
    (sp : ∀ t,0<s t) {r : Nat} (D : Fin r→Fin B.b) (c : Fin r→R) (cp : ∀ d,0<c d)
    (wz : M.w=0) (opp : M.x=(fun j=> -(coordinates (fun d=>v (B.D (D d))) c j)))
    {a e : Nat} {A : Fin a→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (σ : Nat→Nat) (X : HistoricalCompactOn L P.W0 ω v σ)
    (χ : Nat→Nat) (hs : StrictSteps χ) (clk : ∀ t,τ (χ t)=L.σ (σ t))
    (dis : ∀ a b,M.A a≠A b) (dd : ∀ d a,B.D (D d)≠A a) :
    ∀ d,dot (v (B.D (D d))) X.val=0 := by
  let U t := coordinates (fun j=>Z (τ t) (M.A j)) (M.α t)
  let V t := orthogonalResidual (fun j=>P.W (τ t) (M.prep.p j)) (M.prep.hp t) (U t)
  let wt t := compactSiteWeight (fun _ : Fin 1=>V t) 0
  let oppv := fun j=> -M.x j
  have ee : M.x=(fun j=> -((1:R)*oppv j)) := by funext j;dsimp only [oppv];grind only
  let S0 := HistoricalGuardSponsor.ofPreparedRay M.prep M.ag M.ap M.am wt
    (fun _=>le_of_lt (compact_weight_positive _ _)) (wz ▸ M.lw) oppv 1 (by grind only) M.x ee M.lv
  let Packet (seq : Nat→Nat) := ∃ T : HistoricalGuardSponsor (fun t=>P.W (seq t)) (fun t=>Z (seq t))
    P.o (fun D=>D∈base) (fun t=>s (seq t)) K P.S oppv,∀ a b,T.atoms a≠A b
  have old : Packet (fun t=>τ (χ t)) := ⟨S0.along χ hs,dis⟩
  obtain ⟨T,td⟩ : Packet (fun t=>L.σ (σ t)) := (funext clk) ▸ old
  have hx : dot M.x X.val≤0 := X.polarOfDisjointCompactSponsor sp M.x T td
  let V' : Fin (r+1)→Fin (n+7)→R := Fin.cases M.x (fun d=>v (B.D (D d)))
  let w : Fin (r+1)→R := Fin.cases 1 c
  have p j : 0<w j := Fin.cases (motive:=fun j=>0<w j) (by change (0:R)<1;grind only) cp j
  have dep : coordinates V' w=(fun _=>0) := by
    funext a
    simp only [coordinates,AwgnFieldProjection.finSum_succ,V',w,Fin.cases_zero,Fin.cases_succ,Lean.Grind.Semiring.one_mul]
    have e := congrFun opp a
    change M.x a= -(finSum (fun i=>c i*v (B.D (D i)) a)) at e
    grind only
  have pol j : dot (V' j) X.val≤0 := Fin.cases (motive:=fun j=>dot (V' j) X.val≤0) hx
    (fun j=>X.polar _ (B.dm (D j)) (dd j) (B.dz (D j))) j
  exact fun d=>positive_dependency_polar_is_orthogonal V' w p dep X.val pol d.succ

set_option maxHeartbeats 15500000 in
theorem saturated_append_sites_cases {m a r : Nat} (A : Fin (a+1)→CentroidBlock m) (D : Fin r→CentroidBlock m)
    (V : CentroidBlock m) :
    (∀ j,V≠saturatedAppendSites A D j) ↔ ((∀ a,V≠A a) ∧ ∀ d,V≠D d) := by
  have eq : (a+1)+r=(a+r)+1 := by omega
  constructor
  · intro h
    have castback (z : Fin ((a+1)+r)) : Fin.cast eq.symm (Fin.cast eq z)=z := Fin.ext rfl
    constructor
    · intro z
      have q := h (Fin.cast eq (Fin.castAdd r z))
      change V≠Fin.addCases A D (Fin.cast eq.symm (Fin.cast eq (Fin.castAdd r z))) at q
      rwa [castback,Fin.addCases_left] at q
    · intro d
      have q := h (Fin.cast eq (Fin.natAdd (a+1) d))
      change V≠Fin.addCases A D (Fin.cast eq.symm (Fin.cast eq (Fin.natAdd (a+1) d))) at q
      rwa [castback,Fin.addCases_right] at q
  · rintro ⟨ha,hd⟩ j
    exact Fin.addCases (motive:=fun j=>V≠Fin.addCases A D j)
      (fun a=>by simpa only [Fin.addCases_left] using ha a)
      (fun d=>by simpa only [Fin.addCases_right] using hd d) (Fin.cast eq.symm j)

theorem saturated_join_probe_orth_iff {d e r : Nat} (E : Fin e→Fin d→R) (F : Fin r→Fin d→R) (x : Fin d→R) :
    (∀ i,dot (joinVectors E F i) x=0) ↔ ((∀ a,dot (E a) x=0) ∧ ∀ a,dot (F a) x=0) := by
  constructor
  · intro h
    exact ⟨fun a=>by simpa only [joinVectors,Fin.addCases_left] using h (Fin.castAdd r a),
      fun b=>by simpa only [joinVectors,Fin.addCases_right] using h (Fin.natAdd e b)⟩
  · rintro ⟨a,b⟩ j
    exact Fin.addCases (motive:=fun j=>dot (joinVectors E F j) x=0)
      (fun i=>by simpa only [joinVectors,Fin.addCases_left] using a i)
      (fun i=>by simpa only [joinVectors,Fin.addCases_right] using b i) j

set_option maxHeartbeats 21000000 in
theorem SaturatedMacroAt.attach {τ : Nat→Nat} (_ts : StrictSteps τ)
    (M : SaturatedMacroAt B P τ) (K0 : 0≤K) (sp : ∀ t,0<s t)
    {r : Nat} (D : Fin r→Fin B.b) (Di : Function.Injective D)
    (da : ∀ d a,B.D (D d)≠M.A a) (eg : ∀ a d,dot (M.E a) (v (B.D (D d)))=0)
    (c : Fin r→R) (cp : ∀ d,0<c d) (wz : M.w=0)
    (opp : M.x=(fun j=> -(coordinates (fun d=>v (B.D (D d))) c j))) :
    ∃ (κ : Nat→Nat),StrictSteps κ ∧ ∃ O : SaturatedMacroAt B P (fun t=>τ (κ t)),
      (∀ V,(∀ a,V≠O.A a)↔((∀ a,V≠M.A a) ∧ ∀ d,V≠B.D (D d))) ∧
      (∀ x,(∀ a,dot (O.E a) x=0)↔((∀ a,dot (M.E a) x=0) ∧ ∀ d,dot (v (B.D (D d))) x=0)) ∧
      (∀ T : SaturatedMacroAt B P τ,(∀ a b,T.A a≠O.A b)→∀ a,dot (T.E a) O.x=0) := by
  obtain ⟨ρ,rs,L,clk⟩ := M.advance id (fun _=>Nat.lt_succ_self _) D Di da eg c cp wz opp
  let A' := saturatedAppendSites M.A (fun d=>B.D (D d))
  let E' := joinVectors M.E (fun d=>v (B.D (D d)))
  have ata V := saturated_append_sites_cases M.A (fun d=>B.D (D d)) V
  have ete x := saturated_join_probe_orth_iff M.E (fun d=>v (B.D (D d))) x
  have ag j : A' j∈base := Fin.addCases (motive:=fun j=>Fin.addCases M.A (fun d=>B.D (D d)) j∈base)
    (fun a=>by simpa only [Fin.addCases_left] using M.ag a)
    (fun d=>by simpa only [Fin.addCases_right] using B.dm (D d)) (Fin.cast (by omega) j)
  have ij : Function.Injective (Fin.addCases (motive:=fun _=>CentroidBlock m) M.A (fun d=>B.D (D d))) :=
    fin_join_injective_disjoint _ _ M.ai (fun _ _ e=>Di (B.di e)) (fun a d=>Ne.symm (da d a))
  have ai : Function.Injective A' := fun _ _ h=>Fin.ext (congrArg (fun t : Fin ((M.a+1)+r)=>t.val) (ij h))
  have ei : CoordinateIndependent E' := AwgnFieldProjection.independent_orthogonal_join _ _ M.ei
    (independent_injective_owner_subframe _ B.dd D Di) eg
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have ew a b : dot (P.W0 a) (E' b)=0 := (dot_comm _ _).trans ((ete (P.W0 a)).2
    ⟨fun i=>(dot_comm _ _).trans (M.ew a i),fun d=>(dot_comm _ _).trans
      (geo.2.1 _ (B.dm (D d)) _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
        (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm (D d))) a)⟩ b)
  obtain ⟨δ,ds,⟨X⟩⟩ := L.compactOn_some P.WL ag ai sp ω v P.iw P.iv
  let κ := fun t=>ρ (δ t)
  have ks := strict_steps_compose_sequences ρ δ rs ds
  have ce t : L.σ (δ t)=τ (κ t) := clk (δ t)
  have cross : SaturatedMacroForeign B P (fun t=>L.σ (δ t)) A' E' := by
    intro b u C Q T σ Y χ hs same dis i
    let ψ := fun t=>κ (χ t)
    have ps := strict_steps_compose_sequences κ χ ks hs
    have cc t : τ (ψ t)=T.σ (σ t) := (ce (χ t)).symm.trans (same t)
    have disM a b : M.A a≠C b := Ne.symm (((ata (C b)).mp (fun z=>Ne.symm (dis z b))).1 a)
    have disD d b : B.D (D d)≠C b := Ne.symm (((ata (C b)).mp (fun z=>Ne.symm (dis z b))).2 d)
    exact (ete Y.val).2 ⟨M.cross T σ Y ψ ps cc disM,
      M.selected_cross B P sp D c cp wz opp T σ Y ψ ps cc disM disD⟩ i
  let O := SaturatedMacroAt.ofHistory B P L δ ds X ag ai ei ew K0 sp cross
  have packet (t' : Nat→Nat) (M' : SaturatedMacroAt B P t')
      (aa : ∀ V,(∀ a,V≠M'.A a)↔((∀ a,V≠M.A a) ∧ ∀ d,V≠B.D (D d)))
      (ee : ∀ x,(∀ a,dot (M'.E a) x=0)↔((∀ a,dot (M.E a) x=0) ∧ ∀ d,dot (v (B.D (D d))) x=0))
      (oo : ∀ T : SaturatedMacroAt B P τ,(∀ a b,T.A a≠M'.A b)→∀ a,dot (T.E a) M'.x=0)
      (eq : t'=(fun t=>τ (κ t))) :
      ∃ O : SaturatedMacroAt B P (fun t=>τ (κ t)),
        (∀ V,(∀ a,V≠O.A a)↔((∀ a,V≠M.A a) ∧ ∀ d,V≠B.D (D d))) ∧
        (∀ x,(∀ a,dot (O.E a) x=0)↔((∀ a,dot (M.E a) x=0) ∧ ∀ d,dot (v (B.D (D d))) x=0)) ∧
        (∀ T : SaturatedMacroAt B P τ,(∀ a b,T.A a≠O.A b)→∀ a,dot (T.E a) O.x=0) := by
    subst t'
    exact ⟨M',aa,ee,oo⟩
  refine ⟨κ,ks,packet _ O ata ete ?_ (funext ce)⟩
  intro T dis
  exact T.cross L δ X κ ks (fun t=>(ce t).symm) dis

end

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
