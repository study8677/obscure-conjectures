import AWGNThreePairsOneRegularTwoLanesClosed
import AWGNThreePairsOneRegularMacroSingletonHalfplane
import AWGNPairFirstPhysicalRecycledFive
import AWGNOpposedProbedMergeUnderPairGuardFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 22000000 in
theorem ThreePairsOneRegularMultiMacroPacket.opposed_macro_with_singleton_recycled_first_merge {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {A : Fin 3→Fin 2→CentroidBlock m} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : ThreePairsOneRegularMultiMacroPacket base ω v A F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (ag : ∀ i j,A i j∈base) (ai : ∀ i,Function.Injective (A i))
    (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (fi : Function.Injective F) (fg : ∀ i,F i∈base) (fd : ∀ i j k,F i≠A j k)
    (az : ∀ i j,ω (A i j)=0) (ep : ∀ i,0<dot (v (A i 0)) (v (A i 0)))
    (l : Fin 3→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (D : CentroidBlock m) (dg : D∈base) (dz : ω D=0) (dp : 0<dot (v D) (v D))
    (da : ∀ i j,D≠A i j) (df : ∀ i,D≠F i)
    (EI : CoordinateIndependent (fun i=>v (A i 1)))
    (DE : ∀ i,dot (v (A i 1)) (v D)=0)
    (DE0 : ∀ i,dot (v (A i 0)) (v D)=0)
    (r t k : Fin 3) (rt : r≠t) (kr : k≠r) (kt : k≠t)
    (rz : (P.pk r).weight=0) (tz : (P.pk t).weight=0) (kp : 0<(P.pk k).weight)
    (ab : OpposedNormalRays (v D) (P.pk r).val) :
    let M := appendReservedOwner (A r) D
    let E : Fin 2→Fin (n+5)→R := Fin.cases (v (A r 1)) (fun _ : Fin 1=>v D)
    let q := (P.pk t).val
    ∃ σ,StrictSteps σ ∧ ∃ α : Nat→Fin 3→R,
      (∀ t i,0<α t i) ∧ (∀ t,finSum (α t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (σ t)*s (σ t)*zeroSelfDeficit (fun l=>Z (σ t) (M l)) K i j*α t j/α t i) 0) ∧
      (HasTargetDotEdges (2+f) (fun t=>Fin.cases (coordinates (fun j=>Z (σ t) (M j)) (α t))
        (Fin.addCases (m:=1) (fun _=>coordinates (fun j=>Z (σ t) (A k j)) ((P.pk k).α (σ t)))
          (fun i=>Z (σ t) (F i)))) ∨
      (∃ Q : Nat→Fin (n+5)→R,∃ c : R,∃ g : Nat→R,∃ Cal : Nat→Fin 2→Fin 3→R,
        0<c ∧ (∀ t,0<g t) ∧
        RealConverges (fun t=>g t/compactSiteWeight (fun _ : Fin 1=>Q t) 0) 0 ∧
        (∀ i,RealConverges (fun t=>s (σ t)/(g t*α t i)) 0) ∧
        (∀ i j,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (Cal t i j/(g t*α t j))≤C) ∧
        (∀ i j,RealConverges (fun t=>coordinates
          (fun l=>orthogonalResidual (P.W (σ t)) (P.frame.2.2.2.2.2.2.2.1 (σ t)) (Z (σ t) (M l))) (Cal t i) j) (E i j)) ∧
        RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0) 0 ∧
        (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0*Q t j) (-(c*q j))) ∧
        (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0*
          orthogonalResidual (P.W (σ t)) (P.frame.2.2.2.2.2.2.2.1 (σ t))
            (coordinates (fun j=>Z (σ t) (M j)) (α t)) j) (-(c*q j))) ∧
        RelativeScoreTail (fun u=>dot (coordinates (fun j=>Z (σ u) (M j)) (α u))
          (coordinates (fun j=>Z (σ u) (A t j)) ((P.pk t).α (σ u))))
          (fun u=>dot (Q u) (orthogonalResidual (fun i=>P.W (σ u) ((P.pk t).p i))
            ((P.pk t).h (σ u)) (coordinates (fun j=>Z (σ u) (A t j)) ((P.pk t).α (σ u))))) K ∧
        (P.pk k).val=(fun _=>0) ∧ (∀ i,y i=(fun _=>0)))) := by
  intro M E q
  classical
  obtain ⟨QP,_,_,Spa,⟨bc,bc0,bcL⟩,fy⟩ :=
    P.macro_singleton_opposed_halfplane ag dis fg fi fd az l lp lz D dg dz dp da df EI DE r t k rt kr kt rz tz ab
  let fc := fun i=>Classical.choose (fy i)
  have fc0 i : 0≤fc i := (Classical.choose_spec (fy i)).1
  have fcL i j : y i j= -(fc i*q j) := (Classical.choose_spec (fy i)).2 j
  let good := fun D=>D∈base
  obtain ⟨r₀,rp,re⟩ := ab
  obtain ⟨J,α,g,gp,αp,αm,αrate,pr1,pr2,gL,sr,ar,dr⟩ := divergent_pair_with_regular_singleton_recycled_first_five
    P.W P.W0 P.WL Z P.o good s K P.H P.Q P.Sa P.Ga K0 P.frame (A r) D (ag r) dg (ai r) (da r)
    v ω dz (P.pk r) (P.c r) (P.cp r) (P.op r) rz r₀ rp re (ep r) dp (DE0 r) P.iw P.iv
  let ρ := fun t=>t+J
  have ρs : StrictSteps ρ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let Lρ := fun (f : Nat→R) (x : R) (h : RealConverges f x)=>limit_along_strict_steps f x h ρ ρs
  let fρ := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.Sa P.Ga ρ ρs P.frame
  let labels : Fin 2→Fin 3 := Fin.cases t (fun _ : Fin 1=>k)
  let B := fun i=>A (labels i)
  have label1 : labels 1=k := rfl
  have labI : Function.Injective labels := by
    intro i j h
    have H : ∀ i : Fin 2,i=0∨i=1 := by decide
    rcases H i with ei|ei <;> rcases H j with ej|ej <;> subst i <;> subst j
    · rfl
    · exact False.elim (kt h.symm)
    · exact False.elim (kt h)
    · rfl
  have labN i : labels i≠r := Fin.cases (motive:=fun i=>labels i≠r) (Ne.symm rt) (fun _=>kr) i
  let pc := fun i=>(P.pk (labels i)).rebase ρ ρs
  have mg i : good (M i) := Fin.addCases (m:=2) (n:=1) (motive:=fun i=>good (M i))
    (fun j=>by simpa only [M,append_reserved_owner_left] using ag r j)
    (fun j=>by simpa only [M,append_reserved_owner_right] using dg) i
  have mi : Function.Injective M := append_reserved_owner_injective _ _ (ai r) (fun i=>Ne.symm (da r i))
  have md Y (yr : ∀ j,Y≠A r j) (yd : Y≠D) i : Y≠M i :=
    Fin.addCases (m:=2) (n:=1) (motive:=fun i=>Y≠M i)
      (fun j=>by simpa only [M,append_reserved_owner_left] using yr j)
      (fun j=>by simpa only [M,append_reserved_owner_right] using yd) i
  have probe τ i : dot (E i) (orthogonalResidual (P.W (ρ τ)) (P.frame.2.2.2.2.2.2.2.1 (ρ τ))
      (coordinates (fun j=>Z (ρ τ) (M j)) (α τ)))=0 :=
    Fin.cases (motive:=fun i=>dot (E i) (orthogonalResidual (P.W (ρ τ)) (P.frame.2.2.2.2.2.2.2.1 (ρ τ))
      (coordinates (fun j=>Z (ρ τ) (M j)) (α τ)))=0) (pr1 τ) (fun _=>pr2 τ) i
  have Span x (xW : ∀ i,dot (P.W0 i) x=0) (xE : ∀ i,dot (E i) x=0)
      (xB : ∀ i j,dot (v (B i j)) x=0) (xq : dot x q≤0) :
      ∃ c:R,0≤c ∧ ∀ j,x j= -(c*q j) := by
    refine Spa x xW ?_ (xE 1) xq
    intro i
    rcases three_distinct_fin_three_cover r t k i rt kr kt with h|h|h
    · rw [h]; exact xE 0
    · rw [h]; exact xB 0 1
    · rw [h]; exact xB 1 1
  obtain ⟨δ,ds,phase⟩ := opposed_probed_merge_under_pair_guard_five (fun t=>P.W (ρ t)) P.W0
    (fun i j=>Lρ _ _ (P.WL i j)) (fun t=>Z (ρ t)) P.o good (fun t=>s (ρ t)) K P.H P.Q P.Sa P.Ga (fun t=>sp _) fρ
    M mg mi α αp αm αrate E B (fun i=>ag (labels i))
    (fun i j=>md _ (dis (labels i) r (labN i) j) (Ne.symm (da (labels i) j)))
    (fun i j h=>dis _ _ (fun e=>h (labI e))) v ω (fun i=>az (labels i)) (fun i=>l (labels i))
    (fun i=>lp (labels i)) (fun i=>lz (labels i)) pc F fg (fun i=>md _ (fd i r) (Ne.symm (df i)))
    (fun i j=>fd i (labels j)) fi tz QP Span kp bc bc0 bcL fc fc0
    (fun i j=>by change RealConverges (fun u=>Z (ρ u) (F i) j) (-(fc i*q j));rw [←fcL i j];exact Lρ _ _ (P.yf i j)) probe
    (fun D h=>Lρ _ _ (P.iw D h)) (fun D h j=>Lρ _ _ (P.iv D h j))
  let σ := fun u=>ρ (δ u)
  have ss := strict_steps_compose_sequences ρ δ ρs ds
  let Lδ := fun (Y : Nat→R) (x : R) (h : RealConverges Y x)=>limit_along_strict_steps Y x h δ ds
  have sz : (1+f)+1=2+f := by omega
  refine ⟨σ,ss,(fun t=>α (δ t)),(fun t=>αp (δ t)),(fun t=>αm (δ t)),
    (fun i j=>Lδ _ _ (αrate i j)),?_⟩
  rcases phase with done | ⟨Q,c,cp,WL,QL,glob,rel,Bz,Fz⟩
  · apply Or.inl
    have hb j : B 1 j=A k j := by rw [show B 1=A (labels 1) from rfl,label1]
    have hp u : (pc 1).α (δ u)=(P.pk k).α (σ u) := rfl
    simpa only [hb,hp,sz,σ] using done
  · have nz : ∃ j,-(c*q j)≠0 := by
      by_cases N : ∃ j,-(c*q j)≠0
      · exact N
      · exfalso
        have Z : q=(fun _=>0) := by
          funext j
          have eq : -(c*q j)=0 := Classical.byContradiction (fun h=>N ⟨j,h⟩)
          have h := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show c≠0 by grind only)
          have J := congrArg (fun x:R=>x*(1/c)) eq
          grind only
        change 0<dot q q at QP
        rw [Z] at QP
        unfold dot at QP
        simp only [AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero] at QP
        grind only
    obtain ⟨j,nj⟩ := nz
    have gap := vanishing_to_nonzero_scale_ratio
      (fun t=>orthogonalResidual (P.W (σ t)) (P.frame.2.2.2.2.2.2.2.1 (σ t))
        (coordinates (fun i=>Z (σ t) (M i)) (α (δ t))) j)
      (fun t=>g (δ t)) (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0)
      _ nj (fun t=>compact_weight_positive _ _) (Lδ _ _ (gL j)) (glob j)
    let pick : Fin 2→Fin 3 := Fin.cases (Fin.castAdd 1 (1:Fin 2)) (fun _=>Fin.natAdd 2 (0:Fin 1))
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z (σ t) D) 0
    let Cal : Nat→Fin 2→Fin 3→R := fun t i j=>if j=pick i then inv t (M j) else 0
    have atPick i : v (M (pick i))=E i := Fin.cases (motive:=fun i=>v (M (pick i))=E i)
      (by simp only [M,pick,E,Fin.cases_zero,append_reserved_owner_left])
      (fun i=>by simp only [M,pick,E,Fin.cases_succ,append_reserved_owner_right]) i
    have CR i j : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (Cal t i j/(g (δ t)*α (δ t) j))≤C := by
      by_cases h : j=pick i
      · subst j
        have ex : ∃ c:R,RealConverges (fun t=>inv t (M (pick i))/(g (δ t)*α (δ t) (pick i))) c := by
          refine Fin.cases (motive:=fun i=>∃ c:R,RealConverges (fun t=>inv t (M (pick i))/(g (δ t)*α (δ t) (pick i))) c) ?_ ?_ i
          · exact ⟨0,by simpa only [pick,Fin.cases_zero,M,append_reserved_owner_left] using Lδ _ _ ar⟩
          · intro i
            exact ⟨_,by simpa only [pick,Fin.cases_succ,M,append_reserved_owner_right] using Lδ _ _ dr⟩
        obtain ⟨d,dl⟩ := ex
        obtain ⟨C,Cp,N,CN⟩ := eventual_bound _ _ dl
        refine ⟨C,le_of_lt Cp,N,fun t ht=>?_⟩
        simp only [Cal,ite_true]
        have H := CN t ht
        unfold realAbs
        split <;> grind only
      · refine ⟨0,AwgnFieldToolkit.le_refl,0,fun t _=>?_⟩
        have eq : Cal t i j/(g (δ t)*α (δ t) j)=0 := by simp only [Cal,h,ite_false];grind only
        rw [eq];unfold realAbs;split <;> grind only
    have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.Sa P.Ga P.frame
    have normal D (dg : good D) i : dot (P.W0 i) (v D)=0 := geo.2.1 _ dg _ _
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) i
    let Lσ := fun (Y : Nat→R) (x : R) (h : RealConverges Y x)=>limit_along_strict_steps Y x h σ ss
    have CL i j : RealConverges (fun t=>coordinates (fun l=>orthogonalResidual (P.W (σ t))
        (P.frame.2.2.2.2.2.2.2.1 (σ t)) (Z (σ t) (M l))) (Cal t i) j) (E i j) := by
      let X := fun t l=>orthogonalResidual (P.W (σ t)) (P.frame.2.2.2.2.2.2.2.1 (σ t)) (Z (σ t) (M l))
      have Eq t : coordinates (X t) (Cal t i) j=inv t (M (pick i))*X t (pick i) j := by
        unfold coordinates
        have Q : (fun l=>Cal t i l*X t l j)=(fun l=>if l=pick i then inv t (M l)*X t l j else 0) := by
          funext l;dsimp [Cal];split <;> grind only
        rw [Q,AwgnFieldProjection.finSum_single]
      have H := raw_normal_compact_limit_preserved (fun t=>P.W (σ t)) P.W0
        (fun t=>P.frame.2.2.2.2.2.2.2.1 (σ t)) geo.1 (fun i j=>Lσ _ _ (P.WL i j))
        (fun t=>Z (σ t) (M (pick i))) (fun t=>inv t (M (pick i))) (v (M (pick i)))
        (normal _ (mg _)) (fun j=>Lσ _ _ (P.iv _ (mg _) j)) j
      rw [atPick] at H
      simpa only [X,Eq] using H
    refine Or.inr ⟨Q,c,(fun t=>g (δ t)),Cal,cp,(fun t=>gp _),gap,
      (fun i=>Lδ _ _ (sr i)),CR,CL,WL,QL,glob,?_ ,?_ ,?_⟩
    · exact rel
    · funext j;rw [bcL,Bz,AwgnFieldToolkit.zero_mul];grind only
    · intro i;funext j;rw [fcL,Fz i,AwgnFieldToolkit.zero_mul];grind only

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
