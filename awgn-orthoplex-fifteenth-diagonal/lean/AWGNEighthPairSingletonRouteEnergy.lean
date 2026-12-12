import AWGNEighthExteriorThreeSiteRoutesEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks)

set_option maxHeartbeats 1900000 in
theorem eighth_pair_singleton_route_energy {m d k : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m) (F : Fin k→CentroidBlock m)
    (am : ∀ i,A i∈centroidBlocks C) (bm : ∀ i,B i∈centroidBlocks C) (dm : D∈centroidBlocks C)
    (fm : ∀ i,F i∈centroidBlocks C)
    (r : CentroidBlock m→Fin (k+2)) (ra : ∀ i,r (A i)=0) (rd : r D=0)
    (rb : ∀ i,r (B i)=(0:Fin (k+1)).succ) (rf : ∀ i,r (F i)=i.succ.succ)
    (Θ β : Nat→Fin 2→R) (μ : Nat→R) (Θ0 : ∀ t i,0≤Θ t i) (β0 : ∀ t i,0≤β t i) (μ0 : ∀ t,0≤μ t)
    (mass : ∀ t,finSum (Θ t)+μ t=1) (β1 : ∀ t,finSum (β t)=1)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    let z := centroidCodeScaled X T
    let U := fun t j=>coordinates (fun i=>z t (A i)) (Θ t) j+μ t*z t D j
    let V := fun t=>coordinates (fun i=>z t (B i)) (β t)
    (HasTargetDotEdges (k+1) (fun t=>Fin.cases (U t) (Fin.cases (V t) (fun i=>z t (F i)))) ∨
      HasTargetDotEdges (k+1) (fun t=>Fin.cases (U t) (fun i=>z t (F i))) ∨
      HasTargetDotEdges (k+1) (fun t=>Fin.cases (V t) (fun i=>z t (F i)))) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((k+1:Nat):R))*(((k+1:Nat):R))-((k+1:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro z U V edg
  let A' : Fin 3→CentroidBlock m := Fin.cases D A
  let B' : Fin 3→CentroidBlock m := Fin.cases (B 0) (Fin.cases (B 1) (fun _ : Fin 1=>B 1))
  let α : Nat→Fin 3→R := fun t=>Fin.cases (μ t) (Θ t)
  let β' : Nat→Fin 3→R := fun t=>Fin.cases (β t 0) (Fin.cases (β t 1) (fun _ : Fin 1=>0))
  have α1 t : finSum (α t)=1 := by
    unfold α
    rw [AwgnFieldProjection.finSum_succ]
    change μ t+finSum (Θ t)=1
    have H := mass t
    grind only
  have β1' t : finSum (β' t)=1 := by
    unfold β'
    simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
    have H := β1 t
    simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size] at H
    change β t 0+(β t 1+(0+0))=1
    grind only
  have Aeq t : coordinates (fun i=>z t (A' i)) (α t)=U t := by
    funext j
    unfold coordinates U
    rw [AwgnFieldProjection.finSum_succ]
    change μ t*z t D j+finSum (fun i=>Θ t i*z t (A i) j)=
      finSum (fun i=>Θ t i*z t (A i) j)+μ t*z t D j
    grind only
  have Beq t : coordinates (fun i=>z t (B' i)) (β' t)=V t := by
    funext j
    unfold coordinates V
    simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
    change β t 0*z t (B 0) j+(β t 1*z t (B 1) j+(0*z t (B 1) j+0))=
      β t 0*z t (B 0) j+(β t 1*z t (B 1) j+0)
    grind only
  apply eighth_exterior_three_site_edge_routes_energy C hfull reg ho X hX T A' B' F
    (fun i=>Fin.cases dm am i) (fun i=>Fin.cases (bm 0) (fun j=>Fin.cases (bm 1) (fun _=>bm 1) j) i)
    fm r (fun i=>Fin.cases rd ra i) (fun i=>Fin.cases (rb 0) (fun j=>Fin.cases (rb 1) (fun _=>rb 1) j) i) rf
    α β' (fun t i=>Fin.cases (μ0 t) (Θ0 t) i)
    (fun t i=>Fin.cases (β0 t 0) (fun j=>Fin.cases (β0 t 1) (fun _=>AwgnFieldToolkit.le_refl) j) i)
    α1 β1' φ φ0 φ1
  have AA t : coordinates (fun i=>centroidCodeScaled X T t (A' i)) (α t)=U t := Aeq t
  have BB t : coordinates (fun i=>centroidCodeScaled X T t (B' i)) (β' t)=V t := Beq t
  simpa only [AA,BB] using edg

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
