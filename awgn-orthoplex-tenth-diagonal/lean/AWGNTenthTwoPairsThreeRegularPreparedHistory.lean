import AWGNTenthTwoPairsThreeRegularProperFirstHistorical

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 21500000 in
theorem TwoPairsThreeRegularDivergentPacket.prepared_routes_history {m n f b aSize h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : TwoPairsThreeRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : TwoPairsThreeRegularDivergentPacket base ω v L F y Z s K)
    (sp : ∀ t,0<s t)
    (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j k,F i≠L.A j k) (df : ∀ i j,L.D i≠F j)
    (r : Fin 2) (other : 0<(P.pk (other_polar_label r)).weight)
    (pick : Fin b→Fin 3)
    (sepPick : ∀ j,(∀ i,pick i≠j)→∀ i,dot (v (L.D j)) (v (L.D (pick i)))=0)
    (A : Fin aSize→CentroidBlock m) (ag : ∀ i,A i∈base) (ai : Function.Injective A)
    (disA : ∀ D,(∀ j,D≠L.A r j)→(∀ j,D≠L.D (pick j))→∀ i,D≠A i)
    (ρ : Nat→Nat) (es : StrictSteps ρ)
    (α : Nat→Fin aSize→R) (g : Nat→R) (gp : ∀ t,0<g t)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (rate : ∀ i j,RealConverges (fun t=>s (ρ t)*s (ρ t)*zeroSelfDeficit (fun l=>Z (ρ t) (A l)) K i j*α t j/α t i) 0)
    (Ref : Fin h→Fin (n+5)→R)
    (known : ∀ x : Fin (n+5)→R,(∀ i,dot (Ref i) x=0)→
      dot (v (L.A r 0)) x=0 ∧ (∀ j,dot (v (L.D (pick j))) x=0))
    (Cal : Nat→Fin h→Fin aSize→R) :
    let Rho := fun t=>orthogonalResidual (P.W (ρ t)) (P.frame.2.2.2.2.2.2.2.1 (ρ t))
      (coordinates (fun j=>Z (ρ t) (A j)) (α t))
    (∀ t i,dot (Ref i) (Rho t)=0) →
    (∀ j,RealConverges (fun t=>g t*Rho t j) 0) →
    (∀ i,RealConverges (fun t=>s (ρ t)/(g t*α t i)) 0) →
    (∀ i j,i≠j→(NestedPairCoarseGauges (fun t=>s (ρ t)) (fun t=>α t i) (fun t=>α t j)
      (fun t=>centroidRawProfile (Z (ρ t) (A i))) (fun t=>centroidRawProfile (Z (ρ t) (A j)))) ∨
      (NestedDirectedSharpGauges (fun t=>s (ρ t)) (fun t=>α t i) (fun t=>α t j)
        (fun t=>K-dot (Z (ρ t) (A i)) (Z (ρ t) (A j))))) →
    (∀ i j,RealConverges (fun t=>coordinates (fun l=>orthogonalResidual (P.W (ρ t))
      (P.frame.2.2.2.2.2.2.2.1 (ρ t)) (Z (ρ t) (A l))) (Cal t i) j) (Ref i j)) →
    (∀ i j,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (Cal t i j/(g t*α t j))≤C) →
    let o' := other_polar_label r
    ∃ σ,StrictSteps σ ∧ ∃ θ : Nat→Fin aSize→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (σ t)*s (σ t)*zeroSelfDeficit (fun l=>Z (σ t) (A l)) K i j*θ t j/θ t i) 0) ∧
      (HasTargetDotEdges (2+f) (fun t=>Fin.cases (coordinates (fun j=>Z (σ t) (A j)) (θ t))
        (Fin.addCases (m:=1) (fun _=>coordinates (fun i=>Z (σ t) (L.A o' i)) ((P.pk o').α (σ t)))
          (fun i=>Z (σ t) (F i)))) ∨
      (∃ Q : Nat→Fin (n+5)→R,∃ c : Fin 3→R,∃ g : Nat→R,∃ Cal : Nat→Fin h→Fin aSize→R,
        (∀ a,0≤c a) ∧ (∃ a,0<c a) ∧ (∀ a,c (pick a)=0) ∧
        (∀ a a',c a=0→0<c a'→dot (v (L.D a)) (v (L.D a'))=0) ∧
        (∀ a,0<c a→dot (v (L.D a)) (P.pk o').val=0) ∧
        (∀ a,0<c a→∀ i,dot (v (L.D a)) (y i)=0) ∧
        (∀ t,0<g t) ∧ RealConverges (fun t=>g t/compactSiteWeight (fun _ : Fin 1=>Q t) 0) 0 ∧
        (∀ i,RealConverges (fun t=>s (σ t)/(g t*θ t i)) 0) ∧
        (∀ i j,i≠j→(NestedPairCoarseGauges (fun t=>s (σ t)) (fun t=>θ t i) (fun t=>θ t j)
          (fun t=>centroidRawProfile (Z (σ t) (A i))) (fun t=>centroidRawProfile (Z (σ t) (A j)))) ∨
          (NestedDirectedSharpGauges (fun t=>s (σ t)) (fun t=>θ t i) (fun t=>θ t j)
            (fun t=>K-dot (Z (σ t) (A i)) (Z (σ t) (A j))))) ∧
        (∀ i j,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (Cal t i j/(g t*θ t j))≤C) ∧
        (∀ i j,RealConverges (fun t=>coordinates (fun l=>orthogonalResidual (P.W (σ t))
          (P.frame.2.2.2.2.2.2.2.1 (σ t)) (Z (σ t) (A l))) (Cal t i) j) (Ref i j)) ∧
        RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0) 0 ∧
        let x := fun j=> -(coordinates (fun i=>v (L.D i)) c j)
        (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0*Q t j) (x j)) ∧
        (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0*
          orthogonalResidual (P.W (σ t)) (P.frame.2.2.2.2.2.2.2.1 (σ t))
            (coordinates (fun j=>Z (σ t) (A j)) (θ t)) j) (x j)) ∧
        ∀ a,(∀ i,pick i≠a)→RelativeScoreTail
          (fun t=>dot (coordinates (fun j=>Z (σ t) (A j)) (θ t)) (Z (σ t) (L.D a)))
          (fun t=>dot (Q t) (Z (σ t) (L.D a))) K)) := by
  intro Rho probe gL sRoom history cL cRoom o'
  let V := fun i=>v (L.D i)
  let E := fun i=>v (L.A i 0)
  let Head := joinVectors P.W0 E
  let good := fun D=>D∈base
  let B : Fin 1→Fin 2→CentroidBlock m := fun _=>L.A o'
  have ne : o'≠r := other_polar_label_ne _
  let Lρ := fun (X : Nat→R) (c : R) (H : RealConverges X c)=>limit_along_strict_steps X c H ρ es
  let fρ := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.Sa P.Ga ρ es P.frame
  let pc := fun (_ : Fin 1)=>(P.pk o').rebase ρ es
  let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
  obtain ⟨δ,ds,Q,Ω,x,Ω0,xmass,xW,xE,xB,ΩL,xL,xGlob,ext,rel⟩ :=
    antipodal_family_with_recycled_probed_merge_five (fun t=>P.W (ρ t)) P.W0
      (fun i j=>Lρ _ _ (P.WL i j)) (fun t=>Z (ρ t)) P.o good (fun t=>s (ρ t)) K P.H P.Q P.Sa P.Ga (fun t=>sp _) fρ
      A ag ai α ap am rate Ref B (fun _=>L.am o')
      (fun _ i=>disA _ (L.aa o' r ne i) (fun j=>Ne.symm (L.ad (pick j) o' i)))
      (fun i j h=>False.elim (h (Subsingleton.elim i j))) v ω (fun _=>L.az o') (fun _=>L.l o') (fun _=>L.lp o')
      (fun _=>L.lz o') pc F fg (fun i=>disA _ (fa i r) (fun j=>Ne.symm (df (pick j) i)))
      (fun i _=>fa i o') fi probe (fun D h=>Lρ _ _ (P.iw D h)) (fun D h j=>Lρ _ _ (P.iv D h j))
  let σ := fun t=>ρ (δ t)
  have ss := strict_steps_compose_sequences ρ δ es ds
  let Lδ := fun (X : Nat→R) (c : R) (H : RealConverges X c)=>limit_along_strict_steps X c H δ ds
  let Lσ := fun (X : Nat→R) (c : R) (H : RealConverges X c)=>limit_along_strict_steps X c H σ ss
  let U := fun t=>coordinates (fun i=>Z (σ t) (A i)) (α (δ t))
  let Braw := fun t=>coordinates (fun i=>Z (σ t) (L.A o' i)) ((P.pk o').α (σ t))
  let Bpr := fun t=>orthogonalResidual (fun j=>P.W (σ t) ((P.pk o').p j)) ((P.pk o').h (σ t)) (Braw t)
  let ww := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
  let bb := fun t=>compactSiteWeight (fun _ : Fin 1=>Bpr t) 0
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.Sa P.Ga P.frame
  have normal D (dg : good D) i : dot (P.W0 i) (v D)=0 :=
    geom.2.1 _ dg _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) i
  have HI : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 L.ee
    (fun i j=>normal _ (L.am j 0) i)
  have HD i j : dot (Head i) (V j)=0 :=
    Fin.addCases (m:=n) (n:=2) (motive:=fun i=>dot (Head i) (V j)=0)
      (fun i=>by simpa only [Head,joinVectors,Fin.addCases_left] using normal _ (L.dm j) i)
      (fun i=>by simpa only [Head,joinVectors,Fin.addCases_right] using L.eo i j) i
  have HN (i : Fin (n+2)) : dot (Head i) x=0 := by
    have e0 i : dot (E i) x=0 := by
      rcases two_polar_label_covers r i with h|h
      · rw [h];exact (known x xE).1
      · rw [h];exact xB 0 0
    exact Fin.addCases (m:=n) (n:=2) (motive:=fun i=>dot (Head i) x=0)
      (fun i=>by simpa only [Head,joinVectors,Fin.addCases_left] using xW i)
      (fun i=>by simpa only [Head,joinVectors,Fin.addCases_right] using e0 i) i
  have disD j (out : ∀ i,pick i≠j) i : L.D j≠A i :=
    disA _ (L.ad j r) (fun i h=>out i (L.di h.symm)) i
  have xP j : dot (V j) x≤0 := by
    by_cases H : ∃ i,pick i=j
    · obtain ⟨i,h⟩ := H
      have z : dot (V j) x=0 := by rw [←h];exact (known x xE).2 i
      rw [z];exact AwgnFieldToolkit.le_refl
    · rw [dot_comm]
      have RR := ext (L.D j) (L.dm j) (disD j (fun i h=>H ⟨i,h⟩))
      exact normalized_relative_pair_score_nonpositive (fun t=>dot (U t) (Z (σ t) (L.D j))) Q (fun t=>Z (σ t) (L.D j)) ww
        (fun t=>inv (σ t) (L.D j)) K Ω 0 x (V j) RR
        (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _)) ΩL
        (by simpa only [L.dz] using Lσ _ _ (P.iw _ (L.dm j))) (by rw [AwgnFieldToolkit.mul_zero])
        xL (fun i=>Lσ _ _ (P.iv _ (L.dm j) i))
  have BL : RealConverges bb (P.pk o').weight := Lσ _ _ (P.pk o').weightL
  have BX j : RealConverges (fun t=>bb t*Bpr t j) ((P.pk o').val j) := Lσ _ _ ((P.pk o').valL j)
  have bPol i : dot (V i) (P.pk o').val≤0 := by
    rw [dot_comm]
    have RR := relative_score_tail_along_strict_steps _ _ _ σ ss
      (covering_pair_external_relative_five (P.pk o') (L.D i) (L.dm i) (L.ad i o'))
    exact normalized_relative_pair_score_nonpositive (fun t=>dot (Braw t) (Z (σ t) (L.D i))) Bpr (fun t=>Z (σ t) (L.D i)) bb
      (fun t=>inv (σ t) (L.D i)) K (P.pk o').weight 0 (P.pk o').val (V i) RR
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _)) BL
      (by simpa only [L.dz] using Lσ _ _ (P.iw _ (L.dm i))) (by rw [AwgnFieldToolkit.mul_zero])
      BX (fun j=>Lσ _ _ (P.iv _ (L.dm i) j))
  have yPol i j : dot (V i) (y j)≤0 :=
    projected_polar_from_diverging_anchor (fun t=>Z t (L.D i)) (fun t=>Z t (F j))
      (fun t=>inv t (L.D i)) _ _ K (fun _=>le_of_lt (compact_weight_positive _ _))
      (by simpa only [L.dz] using P.iw _ (L.dm i)) (P.iv _ (L.dm i)) (P.yf j)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (L.dm i) (fg j) (df i j))
  have inCone (z : Fin (n+5)→R) (c : Fin 3→R) (eq : z=(fun j=> -(coordinates V c j))) i : dot (Head i) z=0 := by
    rw [eq,show (fun j=> -(coordinates V c j))=(fun j=>(-1:R)*coordinates V c j) by funext j;grind only,
      dot_scale_right_real,AwgnFieldProjection.dot_coordinates]
    simp only [HD,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
  have bNorm i : dot (Head i) (P.pk o').val=0 :=
    inCone _ (P.b (Fin.castAdd f o')) (by simpa only [Fin.addCases_left] using P.be (Fin.castAdd f o')) i
  have yNorm i j : dot (Head i) (y j)=0 :=
    inCone _ (P.b (Fin.natAdd 2 j)) (by simpa only [Fin.addCases_right] using P.be (Fin.natAdd 2 j)) i
  let Raw : Nat→Fin ((1+f)+1)→Fin (n+5)→R := fun t=>Fin.cases (U t)
    (Fin.addCases (m:=1) (fun _=>Braw t) (fun i=>Z (σ t) (F i)))
  let Pr : Nat→Fin ((1+f)+1)→Fin (n+5)→R := fun t=>Fin.cases (Q t)
    (Fin.addCases (m:=1) (fun _=>Bpr t) (fun i=>Z (σ t) (F i)))
  let xi : Fin ((1+f)+1)→Fin (n+5)→R := Fin.cases x (Fin.addCases (m:=1) (fun _=>(P.pk o').val) y)
  let ωi : Fin ((1+f)+1)→R := Fin.cases Ω (Fin.addCases (m:=1) (fun _=>(P.pk o').weight) (fun _ : Fin f=>1))
  let wi : Nat→Fin ((1+f)+1)→R := fun t=>Fin.cases (ww t) (Fin.addCases (m:=1) (fun _=>bb t) (fun _ : Fin f=>1))
  have wp t i : 0≤wi t i := by
    refine Fin.cases (motive:=fun i=>0≤wi t i) (le_of_lt (compact_weight_positive _ _)) ?_ i
    intro j
    exact Fin.addCases (motive:=fun j=>0≤wi t j.succ)
      (fun k=>by simp only [wi,Fin.cases_succ,Fin.addCases_left];exact le_of_lt (compact_weight_positive _ _))
      (fun _=>by simp only [wi,Fin.cases_succ,Fin.addCases_right];grind only) j
  have ωp (i : Fin (1+f)) : 0<ωi i.succ := Fin.addCases (motive:=fun i=>0<ωi i.succ)
    (fun _=>by simpa only [ωi,Fin.cases_succ,Fin.addCases_left] using other)
    (fun _=>by simp only [ωi,Fin.cases_succ,Fin.addCases_right];grind only) i
  have wiL i : RealConverges (fun t=>wi t i) (ωi i) := by
    refine Fin.cases (motive:=fun i=>RealConverges (fun t=>wi t i) (ωi i)) ΩL ?_ i
    intro j
    exact Fin.addCases (motive:=fun j=>RealConverges (fun t=>wi t j.succ) (ωi j.succ))
      (fun _=>by simpa only [wi,ωi,Fin.cases_succ,Fin.addCases_left] using BL)
      (fun _=>by simpa only [wi,ωi,Fin.cases_succ,Fin.addCases_right] using limit_const (1:R)) j
  have xiL i j : RealConverges (fun t=>wi t i*Pr t i j) (xi i j) := by
    refine Fin.cases (motive:=fun i=>RealConverges (fun t=>wi t i*Pr t i j) (xi i j)) (xL j) ?_ i
    intro k
    exact Fin.addCases (motive:=fun k=>RealConverges (fun t=>wi t k.succ*Pr t k.succ j) (xi k.succ j))
      (fun _=>by simpa only [wi,Pr,xi,Fin.cases_succ,Fin.addCases_left] using BX j)
      (fun i=>by simpa only [wi,Pr,xi,Fin.cases_succ,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using Lσ _ _ (P.yf i j)) k
  have support i : ωi i=0→∃ j,xi i j≠0 := by
    refine Fin.cases (motive:=fun i=>ωi i=0→∃ j,xi i j≠0) ?_ ?_ i
    · intro q
      by_cases H : ∃ j,x j≠0
      · exact H
      · exfalso
        have Z : x=(fun _=>0) := funext fun j=>Classical.byContradiction (fun n=>H ⟨j,n⟩)
        change Ω=0 at q
        rw [q,Z] at xmass
        simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at xmass
        grind only
    · intro j h
      have H := ωp j
      grind only
  have hn i j : dot (Head i) (xi j)=0 := by
    refine Fin.cases (motive:=fun j=>dot (Head i) (xi j)=0) (HN i) ?_ j
    intro l
    exact Fin.addCases (motive:=fun l=>dot (Head i) (xi l.succ)=0)
      (fun _=>by simpa only [xi,Fin.cases_succ,Fin.addCases_left] using bNorm i)
      (fun j=>by simpa only [xi,Fin.cases_succ,Fin.addCases_right] using yNorm i j) l
  have pol i j : dot (V i) (xi j)≤0 := by
    refine Fin.cases (motive:=fun j=>dot (V i) (xi j)≤0) (xP i) ?_ j
    intro l
    exact Fin.addCases (motive:=fun l=>dot (V i) (xi l.succ)≤0)
      (fun _=>by simpa only [xi,Fin.cases_succ,Fin.addCases_left] using bPol i)
      (fun j=>by simpa only [xi,Fin.cases_succ,Fin.addCases_right] using yPol i j) l
  have Rl i j (ne : i≠j) : RelativeScoreTail (fun t=>dot (Raw t i) (Raw t j)) (fun t=>dot (Pr t i) (Pr t j)) K := rel i j ne
  have sz : (1+f)+1=2+f := by omega
  refine ⟨σ,ss,(fun t=>α (δ t)),(fun t=>ap (δ t)),(fun t=>am (δ t)),(fun i j=>Lδ _ _ (rate i j)),?_⟩
  rcases bounded_or_active_support_full_polar_any_family Head HI V L.dd HD L.dn Raw Pr K wi ωi xi wp
    (fun i=>Fin.cases (motive:=fun i=>0≤ωi i) Ω0 (fun j=>le_of_lt (ωp j)) i) wiL xiL support hn pol Rl
    with H|⟨i,iz,c,c0,ce,act',block,perp⟩
  · exact Or.inl (by simpa only [Raw,U,Braw,sz] using H)
  · have izero : i=0 := by
      revert iz
      refine Fin.cases (motive:=fun i=>ωi i=0→i=0) (fun _=>rfl) ?_ i
      intro j z
      have P := ωp j
      grind only
    subst i
    have oz : Ω=0 := iz
    have Xe : x=(fun j=> -(coordinates V c j)) := ce
    have actGone i : c (pick i)=0 := by
      have coeffSplit : ∀ j, (∃ i,pick i=j)→dot (V j) (coordinates V c)=0 := by
        intro j h
        obtain ⟨i,hi⟩ := h
        rw [←hi]
        have O := (known x xE).2 i
        change dot (V (pick i)) x=0 at O
        rw [Xe,show (fun j=> -(coordinates V c j))=(fun j=>(-1:R)*coordinates V c j) by funext j;grind only,dot_scale_right_real] at O
        grind only
      exact active_columns_zero_of_orthogonal_to_separated_support_history V L.dd pick c coeffSplit sepPick i
    have nonzero : ∃ j,x j≠0 := support 0 oz
    obtain ⟨j,nj⟩ := nonzero
    have gap := vanishing_to_nonzero_scale_ratio
      (fun t=>orthogonalResidual (P.W (σ t)) (P.frame.2.2.2.2.2.2.2.1 (σ t)) (U t) j)
      (fun t=>g (δ t)) ww _ nj (fun _=>compact_weight_positive _ _) (Lδ _ _ (gL j)) (xGlob j)
    have room' i j : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (Cal (δ t) i j/(g (δ t)*α (δ t) j))≤C := by
      obtain ⟨C,C0,N,H⟩ := cRoom i j
      exact ⟨C,C0,N,fun t ht=>H _ (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id δ ds t))⟩
    have Hs i j (ne : i≠j) :=
      (history i j ne).elim
        (fun h=>Or.inl (nested_pair_coarse_along_steps _ _ _ _ _ δ ds h))
        (fun h=>Or.inr (nested_directed_sharp_along_steps _ _ _ _ δ ds h))
    refine Or.inr ⟨Q,c,(fun t=>g (δ t)),(fun t=>Cal (δ t)),c0,act',actGone,block,?_,?_,
      (fun t=>gp _),gap,(fun i=>Lδ _ _ (sRoom i)),Hs,room',(fun i j=>Lδ _ _ (cL i j)),?_,?_,?_,?_⟩
    · intro a ap
      simpa only [xi,Fin.cases_succ,Fin.addCases_left] using perp a ap ((Fin.castAdd f (0:Fin 1)).succ)
        (Ne.symm (Fin.succ_ne_zero _))
    · intro a ap i
      simpa only [xi,Fin.cases_succ,Fin.addCases_right] using perp a ap ((Fin.natAdd 1 i).succ)
        (Ne.symm (Fin.succ_ne_zero _))
    · simpa only [oz] using ΩL
    · intro j;rw [←Xe];exact xL j
    · intro j;rw [←Xe];exact xGlob j
    · intro a hn;exact ext (L.D a) (L.dm a) (disD a hn)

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
