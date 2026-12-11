import AWGNOneMacroHistoryStateSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 26500000 in
theorem OneMacroHistoryStateSevenResidual.advance {m n f d b : Nat}
    {base : List (CentroidBlock m)} {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+7)→R}
    (L : OneMacroHistoryStateSevenResidual base W W0 Z o s K H Q S G fr ω v F y d b)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (B : PreparedBlockCrossBudget (fun t=>W (L.stage.σ (σ t))) (fun t=>Z (L.stage.σ (σ t))) o
      (fun D=>D∈base) (fun t=>s (L.stage.σ (σ t))) K S L.A (fun t=>L.stage.θ (σ t)))
    (x : Fin (n+7)→R) (xnz : ∃ j,x j≠0) (c : Fin b→R) (c0 : ∀ i,0≤c i) (act : ∃ i,0<c i)
    (rep : x=(fun j=> -(coordinates (fun i=>v (L.D i)) c j)))
    (sep : ∀ i j,c i=0→0<c j→dot (v (L.D i)) (v (L.D j))=0)
    (perp : ∀ i,0<c i→∀ j,dot (v (L.D i)) (y j)=0) :
    let ρ := fun t=>L.stage.σ (σ t)
    let U := fun t=>coordinates (fun i=>Z (ρ t) (L.A i)) (L.stage.θ (σ t))
    let P := fun t=>orthogonalResidual (fun i=>W (ρ t) (B.p i)) (B.hp t) (U t)
    let q := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
    let norm := fun t=>orthogonalResidual (W (ρ t)) (fr.2.2.2.2.2.2.2.1 (ρ t)) (U t)
    RealConverges q 0 →
    (∀ j,RealConverges (fun t=>q t*P t j) (x j)) →
    (∀ j,RealConverges (fun t=>q t*norm t j) (x j)) →
    ∃ k : Nat,k<b ∧ Nonempty (OneMacroHistoryStateSevenResidual base W W0 Z o s K H Q S G fr ω v F y d k) := by
  intro ρ U P q norm qL xL xG
  let A := L.A
  let E := L.E
  let V := fun i=>v (L.D i)
  let M := L.stage
  obtain ⟨a,k,ab,apos,take,stay,ti,si,tp,sz,apart,repr⟩ := finite_guard_support_partition V c c0 act
  let D' := fun i=>L.D (stay i)
  let T := fun i=>L.D (take i)
  let V' := fun i=>v (T i)
  let E' := joinVectors E V'
  let A' : Fin (L.a+a)→CentroidBlock m := Fin.addCases A T
  have sep' i j : dot (V (stay i)) (V (take j))=0 := sep _ _ (sz i) (tp j)
  have vAid : Function.Injective T := fun _ _ e=>ti (L.di e)
  have Ai : Function.Injective A' := fin_join_injective_disjoint _ _ L.ai vAid (fun i j=>Ne.symm (L.da (take j) i))
  have H0 a : ω (T a)=0 := L.dz (take a)
  have Ag i : A' i∈base := Fin.addCases (motive:=fun i=>A' i∈base)
    (fun i=>by simpa only [A',Fin.addCases_left] using L.ag i)
    (fun i=>by simpa only [A',Fin.addCases_right] using L.dg (take i)) i
  have EV i j : dot (E i) (V' j)=0 := L.ed i (take j)
  have vI : CoordinateIndependent V' := independent_injective_owner_subframe _ L.vi take (fun _ _ h=>ti h)
  have Ei : CoordinateIndependent E' := AwgnFieldProjection.independent_orthogonal_join _ _ L.ei vI EV
  let good := fun D=>D∈base
  have g := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have WN D (dg : good D) i : dot (W0 i) (v D)=0 := g.2.1 _ dg _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (iv _ dg) i
  have EW i j : dot (W0 i) (E' j)=0 := Fin.addCases (motive:=fun j=>dot (W0 i) (E' j)=0)
    (fun j=>by simpa only [E',joinVectors,Fin.addCases_left] using L.ew i j)
    (fun j=>by simpa only [E',joinVectors,Fin.addCases_right] using WN _ (L.dg (take j)) i) j
  have rs : StrictSteps ρ := strict_steps_compose_sequences M.σ σ M.ss ss
  let Lρ := fun (u : Nat→R) (c : R) (h : RealConverges u c)=>limit_along_strict_steps u c h ρ rs
  let LS := fun (u : Nat→R) (c : R) (h : RealConverges u c)=>limit_along_strict_steps u c h σ ss
  let frρ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G ρ rs fr
  obtain ⟨j,xj⟩ := xnz
  have gap := vanishing_to_nonzero_scale_ratio (fun t=>norm t j) (fun t=>M.g (σ t)) q _ xj
    (fun _=>compact_weight_positive _ _) (LS _ _ (M.small j)) (xG j)
  have room i j : ∃ D:R,0≤D ∧ ∃ N,∀ t,N≤t→realAbs (M.Cal (σ t) i j/(M.g (σ t)*M.θ (σ t) j))≤D := by
    obtain ⟨D,D0,N,hn⟩ := M.cRoom i j
    exact ⟨D,D0,N,fun t h=>hn _ (Nat.le_trans h (AwgnBisection.strict_steps_ge_id σ ss t))⟩
  have hist i j (ne : i≠j) := (M.hist i j ne).elim
    (fun h=>Or.inl (nested_pair_coarse_along_steps _ _ _ _ _ σ ss h))
    (fun h=>Or.inr (nested_directed_sharp_along_steps _ _ _ _ σ ss h))
  let z := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z (ρ t) (T i)) 0
  have zL i : RealConverges (fun t=>z t i) 0 := by simpa only [z,T,L.dz (take i)] using Lρ _ _ (iw _ (L.dg (take i)))
  have vL i j : RealConverges (fun t=>z t i*Z (ρ t) (T i) j) (V' i j) := Lρ _ _ (iv _ (L.dg (take i)) j)
  have deficit i : RealConverges (fun t=>q t*z t i*(K-dot (U t) (Z (ρ t) (T i)))) (-(dot x (V' i))) :=
    nested_fine_macro_deficit_limit U (fun t=>Z (ρ t) (T i)) P (fun t=>Z (ρ t) (T i))
      q (fun t=>z t i) K x (V' i) (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>le_of_lt (compact_weight_positive _ _)) qL (zL i) xL (vL i)
      (B.external_relative _ (L.dg (take i)) (L.da (take i)))
  have ant : x=(fun j=> -(coordinates V' (fun i=>c (take i)) j)) := by
    change x=(fun j=> -(coordinates (fun i=>V (take i)) (fun i=>c (take i)) j))
    rw [←repr];exact rep
  obtain ⟨J,θ,tp',tm,rate,probe,γ,gp,small,sr,hist',Cal,cL,cRoom⟩ :=
    multistage_regular_fixed_probes_history (fun t=>W (ρ t)) W0 g.1 (fun i j=>Lρ _ _ (WL i j))
      E V' Ei EW (fun t=>Z (ρ t)) o good A T Ag Ai (fun t=>s (ρ t)) q (fun t=>M.g (σ t))
      K H Q S G frρ K0 (fun t=>sp _) (fun t=>M.gp _) (fun _=>compact_weight_positive _ _) gap
      (fun t=>M.θ (σ t)) (fun t=>M.Cal (σ t)) (fun t=>M.tp _) (fun t=>M.tm _) room
      x (fun i=>c (take i)) (fun i=> -(dot x (V' i))) tp ant (fun i j=>LS _ _ (M.cL i j))
      vL zL xG deficit (fun i=>LS _ _ (M.sr i)) hist
  have fA i : ∀ j,F i≠A' j := Fin.addCases (motive:=fun j=>F i≠A' j)
    (fun j=>by simpa only [A',Fin.addCases_left] using L.fa i j)
    (fun j=>by simpa only [A',Fin.addCases_right] using Ne.symm (L.df (take j) i))
  have dA i : ∀ j,D' i≠A' j := Fin.addCases (motive:=fun j=>D' i≠A' j)
    (fun j=>by simpa only [A',Fin.addCases_left] using L.da (stay i) j)
    (fun j=>by simpa only [A',Fin.addCases_right] using (fun h=>apart j i (L.di h).symm : D' i≠T j))
  have ed i j : dot (E' i) (v (D' j))=0 := Fin.addCases (motive:=fun i=>dot (E' i) (v (D' j))=0)
    (fun i=>by simpa only [E',joinVectors,Fin.addCases_left] using L.ed i (stay j))
    (fun i=>by simpa only [E',joinVectors,Fin.addCases_right] using (dot_comm _ _).trans (sep' j i)) i
  have ey i j : dot (E' i) (y j)=0 := Fin.addCases (motive:=fun i=>dot (E' i) (y j)=0)
    (fun i=>by simpa only [E',joinVectors,Fin.addCases_left] using L.ey i j)
    (fun i=>by simpa only [E',joinVectors,Fin.addCases_right] using perp (take i) (tp i) j) i
  let stage : ActivatedSimplexGuards W Z o good s K H Q S G fr A' E' :=
    ⟨(fun t=>ρ (t+J)),strict_steps_compose_sequences ρ (fun t=>t+J) rs
      (fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J),θ,tp',tm,rate,probe,γ,gp,small,sr,hist',Cal,cL,cRoom⟩
  have dim := L.size
  exact ⟨k,by omega,⟨⟨L.a+a,L.e+a,by omega,A',E',D',by omega,Ag,Ai,fA,
    (fun i=>L.dg (stay i)),(fun _ _ h=>si (L.di h)),dA,(fun i=>L.df (stay i)),(fun i=>L.dz (stay i)),
    Ei,EW,ed,ey,independent_injective_owner_subframe _ L.vi stay (fun _ _ h=>si h),
    (fun i j ne=>L.off (stay i) (stay j) (fun h=>ne (si h))),stage⟩⟩⟩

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
