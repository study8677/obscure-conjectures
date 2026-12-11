import AWGNSingularThreeTailCountSix
import AWGNTenthWeightedLowMultiIndependentSixResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks countSites CoordinateIndependent VectorBlock joinVectors)
open AwgnBisection (StrictSteps)

def TwelfthResidualShape (h q b : Nat) : Prop :=
  ¬(h=9 ∧ b=0) ∧ ¬(b=1 ∧ q+6=h) ∧ ¬(b=0 ∧ q+5=h)

set_option maxHeartbeats 12000000 in
theorem twelfth_multisimplex_labels_with_four_pair_witness_shape {m n h f : Nat} (base : List (CentroidBlock m))
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+6)→R)
    (mass : ∀ B∈base,ω B+coordSize (v B)=1)
    (HH FF : List (CentroidBlock m)) (Hn : HH.Nodup) (Fn : FF.Nodup)
    (HS : HH⊆base) (FS : FF⊆base)
    (hz : ∀ i∈HH,ω i=0) (fp : ∀ i∈FF,0<ω i) (len : HH.length=h) (fl : FF.length=f)
    (y : Fin h→Fin 6→R) (u : Fin h→R) (up : ∀ i,0<u i)
    (g : ∀ i j,dot (v (HH.get (Fin.cast len.symm i))) (v (HH.get (Fin.cast len.symm j)))=dot (y i) (y j))
    (nonac : ∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0)
    {L₀ : List (VectorBlock R 6)} {O₀ : OriginData (fun i j=>y i j/u i) L₀} (C₀ : IndexedRank (fun i j=>y i j/u i) O₀)
    (OC : O₀.flatten.Perm (List.finRange h))
    (conn : ∀ D∈L₀,AwgnFieldProjection.ConnectedUnitBlock D) (OO : L₀.Pairwise orthogBlocks)
    (multi : 2≤C₀.singularCount) :
    ∃ B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h,
      (h≤6→B.q=3→∀ i,B.k i=1) ∧ ((h=9 ∧ B.b=1 ∨ h=8 ∧ B.b=0)→B.q=4→∀ i,B.k i=1) ∧ ((h=7 ∧ B.b=0 ∨ h=8 ∧ B.b=1)→B.q=3→∀ i j k,i≠j→i≠k→j≠k→(B.k i+B.k j)+B.k k=4) ∧ B.q=C₀.singularCount ∧ B.b=countSites C₀.regularBlocks := by
  let b := countSites C₀.regularBlocks
  let S := C₀.singularBlocks
  let q := S.length
  let k := fun i : Fin q=>(S.get i).count-1
  let a := countSites S-q
  let d :=6-(a+b)
  have len0 : countSites L₀=h := by
    have e := OC.length_eq
    rwa [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at e
  have eq : q=C₀.singularCount := C₀.anchor_count.2
  have count : a+b+q=h := by
    have E := C₀.split_cardinalities.1
    have F := C₀.split_cardinalities.2
    change b+countSites C₀.singularTails+C₀.singularCount=countSites L₀ at E
    change b+countSites S=countSites L₀ at F
    dsimp [a]
    omega
  have lb : 2*q≤countSites S := AwgnFieldProjection.count_sites_constant_lower S (AwgnFieldProjection.singular_block_at_least_two C₀)
  have mb : 2*q+b≤h := by
    have HE := C₀.split_cardinalities.2
    change b+countSites S=countSites L₀ at HE
    omega
  have kp i : 0<k i := by
    have E := AwgnFieldProjection.singular_block_at_least_two C₀ _ (S.get_mem i)
    change 2≤(S.get i).count at E
    change 0<(S.get i).count-1
    omega
  have pp (small : h≤6) (hq : q=3) (i : Fin q) : k i=1 := by
    have HE := C₀.split_cardinalities.2
    change b+countSites S=countSites L₀ at HE
    have C : countSites S=2*S.length := by change countSites S=2*q;omega
    have all := AwgnFieldProjection.count_sites_constant_eq S (AwgnFieldProjection.singular_block_at_least_two C₀) C
    have E := all _ (S.get_mem i)
    change (S.get i).count-1=1
    omega
  have two (hq : q=2) (i j : Fin q) (ne : i≠j) : k i+k j=a := by
    have localSum (A : List (VectorBlock R 6)) (hA : A.length=2)
        (i j : Fin A.length) (ne : i≠j) (spos : ∀ B∈A,0<B.count) :
        ((A.get i).count-1)+((A.get j).count-1)=countSites A-A.length := by
      match A with
      | [X,Y] =>
        have hx := spos X List.mem_cons_self
        have hy := spos Y (List.mem_cons_of_mem _ List.mem_cons_self)
        have H (i j : Fin 2) (ne : i≠j) :
            (([X,Y].get i).count-1)+(([X,Y].get j).count-1)=countSites [X,Y]-([X,Y] : List _).length := by
          have fcases (i : Fin 2) : i=0 ∨ i=1 := by
            have P := i.isLt
            by_cases z : i.val=0
            · exact Or.inl (Fin.ext z)
            · exact Or.inr (Fin.ext (by change i.val=1;omega))
          rcases fcases i with rfl|rfl <;> rcases fcases j with rfl|rfl
          · exact False.elim (ne rfl)
          · change (X.count-1)+(Y.count-1)=X.count+(Y.count+0)-2
            omega
          · change (Y.count-1)+(X.count-1)=X.count+(Y.count+0)-2
            omega
          · exact False.elim (ne rfl)
        exact H i j ne
      | [] => cases hA
      | [_] => cases hA
      | _::_::_::_ => simp only [List.length_cons] at hA; omega
    exact localSum S hq i j ne (fun D hm=>(conn D (C₀.singular_whole_subset hm)).nonempty)
  have K := C₀.kept_summary.1
  have KI := C₀.kept_summary.2.2.1
  have rk := AwgnFieldProjection.pairwise_orthogonal_blocks_dimension C₀.keptBlocks KI (C₀.kept_orthogonal OO)
  have size : a+d+b=6 := by dsimp [d];omega
  obtain ⟨D,dm,dz,A,am,az,da,ed,dis,ai,ao,l,lp,lm,lz,aff,tail,di,dd,doff⟩ :=
    actual_singular_family_local_tails_with_regular_fiveSixResidual base HH Hn HS len ω v hz mass y u up g nonac
      C₀ OC conn OO (show countSites C₀.regularBlocks=b from rfl)
  have spos (i : Fin q) : 0<(S.get i).count := (conn _ (C₀.singular_whole_subset (S.get_mem i))).nonempty
  obtain ⟨pick,EI⟩ := variable_simplex_independent_tails S spos (fun i j=>v (A i j)) tail ao
  let F := fun i : Fin f=>FF.get (Fin.cast fl.symm i)
  have fm i : F i∈base := FS (FF.get_mem _)
  have fpos i : 0<ω (F i) := fp _ (FF.get_mem _)
  have fd i j k : F i≠A j k := by
    intro E
    have P := fpos i
    rw [E,az] at P
    grind only
  have df i j : D i≠F j := by
    intro E
    have P := fpos j
    rw [←E,dz] at P
    grind only
  have fi : Function.Injective F := by
    intro a b E
    have h := nodup_list_get_inj Fn _ _ E
    exact Fin.ext (congrArg (fun q : Fin FF.length=>q.val) h)
  have pp4 (hh : h=9 ∧ b=1 ∨ h=8 ∧ b=0) (hq : q=4) (i : Fin q) : k i=1 := by
    have HE := C₀.split_cardinalities.2
    change b+countSites S=countSites L₀ at HE
    have C : countSites S=2*S.length := by change countSites S=2*q;omega
    have all := AwgnFieldProjection.count_sites_constant_eq S (AwgnFieldProjection.singular_block_at_least_two C₀) C
    have E := all _ (S.get_mem i)
    change (S.get i).count-1=1
    omega
  have p7 (hh : h=7 ∧ b=0 ∨ h=8 ∧ b=1) (hq : q=3) (i j l : Fin q) (ij : i≠j) (il : i≠l) (jl : j≠l) :
      (k i+k j)+k l=4 := by
    have H := three_block_tails_count_six S hq (fun D hm=>(conn D (C₀.singular_whole_subset hm)).nonempty) i j l ij il jl
    have K := C₀.split_cardinalities.2
    change b+countSites S=countSites L₀ at K
    change (k i+k j)+k l=countSites S-3 at H
    rcases hh with ⟨h7,b0⟩|⟨h8,b1⟩ <;> omega
  exact ⟨⟨q,a,b,d,k,by omega,size,count,mb,kp,two,A,am,az,dis,ai,ao,D,dm,dz,da,ed,di,dd,doff,l,lp,lm,lz,aff,tail,
    pick,EI,F,fm,fpos,fi,fd,df⟩,pp,pp4,p7,eq,rfl⟩

set_option maxHeartbeats 13000000 in
theorem weighted_twelfth_multisimplex_with_four_pair_witness_shape {m n h f : Nat}
    {V : Fin m→Fin (n+6)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=n)
    (X : Nat→Fin m→Fin (n+6)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (hk0 : 0≤K) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+6)→R)
    (h0 : ∀ t B,0≤w t B)
    (hw : ∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B))
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*T t*B.center X t j) (v B j))
    (mass : ∀ B∈centroidBlocks C,ω B+coordSize (v B)=1)
    (finite : ∀ B∈centroidBlocks C,0<ω B→∀ j,RealConverges (fun t=>T t*B.center X t j) (v B j/ω B))
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u)
    (HH FF : List (CentroidBlock m)) (Hn : HH.Nodup) (Fn : FF.Nodup)
    (HS : HH⊆centroidBlocks C) (FS : FF⊆centroidBlocks C)
    (hz : ∀ i∈HH,ω i=0) (fp : ∀ i∈FF,0<ω i) (len : HH.length=h) (fl : FF.length=f)
    (y : Fin h→Fin 6→R) (u : Fin h→R) (up : ∀ i,0<u i)
    (g : ∀ i j,dot (v (HH.get (Fin.cast len.symm i))) (v (HH.get (Fin.cast len.symm j)))=dot (y i) (y j))
    (nonac : ∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0)
    {L₀ : List (VectorBlock R 6)} {O₀ : OriginData (fun i j=>y i j/u i) L₀} (C₀ : IndexedRank (fun i j=>y i j/u i) O₀)
    (OC : O₀.flatten.Perm (List.finRange h))
    (conn : ∀ D∈L₀,AwgnFieldProjection.ConnectedUnitBlock D) (OO : L₀.Pairwise orthogBlocks)
    (multi : 2≤C₀.singularCount)
    (shape : TwelfthResidualShape h C₀.singularCount (countSites C₀.regularBlocks))
    (remaining : ∀ (σ : Nat→Nat),StrictSteps σ→
      ∀ (B : TenthLowFamilyLabelsSixResidual (f:=f) (centroidBlocks C) ω v h)
        (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈centroidBlocks C) (fun t=>centroidCodeScaled X T (σ t))
          (fun t=>(1:R)/T (σ t)) K B.A ω v B.l),
      ((h≤6→B.q=3→∀ i,B.k i=1) ∧ ((h=9 ∧ B.b=1 ∨ h=8 ∧ B.b=0)→B.q=4→∀ i,B.k i=1) ∧ ((h=7 ∧ B.b=0 ∨ h=8 ∧ B.b=1)→B.q=3→∀ i j k,i≠j→i≠k→j≠k→(B.k i+B.k j)+B.k k=4)) → B.dependent P → TwelfthResidualShape h B.q B.b →
      ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*((((f+h-6:Nat):R))*(((f+h-6:Nat):R))-((f+h-6:Nat):R))-ε≤
          orderedTangentEnergy φ (T (σ (τ t))*T (σ (τ t))) (X (σ (τ t)))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((f+h-6:Nat):R))*(((f+h-6:Nat):R))-((f+h-6:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  classical
  obtain ⟨B,bp₀,bp₁,bp₂,bq,bb⟩ := twelfth_multisimplex_labels_with_four_pair_witness_shape (centroidBlocks C) ω v mass HH FF Hn Fn HS FS hz fp len fl y u up
    g nonac C₀ OC conn OO multi
  have budget : B.a+B.d+B.b=6 := B.size
  have height : B.a+B.b+B.q=h := B.height_count
  have target : B.q+f-B.d=f+h-6 := by omega
  have rank : countSites C.singularTails=n := by
    have z : countSites C.regularBlocks=0 := by simp [reg,countSites]
    have p := C.split_cardinalities.1
    have q := C.kept_summary.1
    omega
  have lim (D : CentroidBlock m) (dm : D∈centroidBlocks C) t :
      RealConverges (fun s=>w s D*centroidCodeScaled X T s D t) (v D t) := by
    have H := hv D dm t
    unfold centroidCodeScaled
    have E : (fun s=>w s D*(T s*D.center X s t))=(fun s=>w s D*T s*D.center X s t) := by funext s;grind only
    rwa [E]
  apply eventual_lower_via_subsequence (fun t=>orderedTangentEnergy φ (T t*T t) (X t))
  intro σ ss
  let LL := fun (Y : Nat→R) (a : R) (h : RealConverges Y a)=>limit_along_strict_steps Y a h σ ss
  have hT' : DivergesPositively (fun t=>T (σ t)) := by
    intro a
    obtain ⟨N,H⟩ := hT a
    exact ⟨N,fun t ht=>H (σ t) (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id σ ss t))⟩
  obtain ⟨τ,ts,⟨P⟩⟩ := tenth_actual_variable_simplex_frameSixResidual B.k C full reg ho
    (fun t=>X (σ t)) (fun i j=>LL _ _ (hX i j)) (fun t=>T (σ t)) rank K hk0 (fun t=>ht _) hT' (fun t=>cap _)
    (fun t=>w (σ t)) ω v (fun t=>h0 _) (fun D dh=>LL _ _ (hw D dh)) (fun D dh j=>LL _ _ (lim D dh j))
    mass B.A B.am B.l B.lp B.lm B.lz B.aff
  let ψ := fun t=>σ (τ t)
  have ψs : StrictSteps ψ := strict_steps_compose_sequences σ τ ss ts
  by_cases dep : B.dependent P
  · obtain ⟨ρ,E⟩ := remaining ψ ψs B P ⟨bp₀,bp₁,bp₂⟩ dep (by simpa only [bq,bb] using shape)
    exact ⟨fun t=>τ (ρ t),E⟩
  have ind z (E : Fin z→Fin B.q) (Ei : Function.Injective E) (Ez : ∀ i,(P.cov (E i)).pk.weight=0) :
      CoordinateIndependent (joinVectors (fun i=>v (B.D i)) (fun i=>(P.cov (E i)).pk.val)) := by
    apply Classical.byContradiction
    exact fun notind=>dep ⟨z,E,Ei,Ez,notind⟩
  let Lψ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H ψ ψs
  let vf := fun i j=>v (B.F i) j/ω (B.F i)
  have yl i j := Lψ _ _ (finite _ (B.fm i) (B.fp i) j)
  have E := TenthVariableSimplexFrameSixResidual.independent_energy C full reg ho (fun t=>X (ψ t)) (fun i j=>Lψ _ _ (hX i j))
    (fun t=>T (ψ t)) (fun t=>(1:R)/T (ψ t)) K B.size (by have m:=B.multi;omega)
    B.A B.am B.dis B.F B.fm B.fi B.fa B.D B.dm B.da B.df ω v B.az B.dz B.l B.lp B.lz
    B.pick B.ei B.ed B.doff vf yl P ind φ φ0 φ1
  exact ⟨τ,by simpa only [target] using E⟩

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
