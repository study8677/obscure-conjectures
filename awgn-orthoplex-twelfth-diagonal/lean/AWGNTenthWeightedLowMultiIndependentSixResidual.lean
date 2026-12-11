import AWGNTenthLowVariableSimplexLabelsSixResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks countSites CoordinateIndependent VectorBlock joinVectors)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 13000000 in
theorem weighted_tenth_low_multisimplex_reduce_to_dependentSixResidual {m n h f : Nat}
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
    (remaining : ∀ (σ : Nat→Nat),StrictSteps σ→
      ∀ (B : TenthLowFamilyLabelsSixResidual (f:=f) (centroidBlocks C) ω v h)
        (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈centroidBlocks C) (fun t=>centroidCodeScaled X T (σ t))
          (fun t=>(1:R)/T (σ t)) K B.A ω v B.l),
      B.dependent P →
      ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*((((f+h-6:Nat):R))*(((f+h-6:Nat):R))-((f+h-6:Nat):R))-ε≤
          orderedTangentEnergy φ (T (σ (τ t))*T (σ (τ t))) (X (σ (τ t)))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((f+h-6:Nat):R))*(((f+h-6:Nat):R))-((f+h-6:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  classical
  obtain ⟨B⟩ := tenth_low_multisimplex_labelsSixResidual (centroidBlocks C) ω v mass HH FF Hn Fn HS FS hz fp len fl y u up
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
  · obtain ⟨ρ,E⟩ := remaining ψ ψs B P dep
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
