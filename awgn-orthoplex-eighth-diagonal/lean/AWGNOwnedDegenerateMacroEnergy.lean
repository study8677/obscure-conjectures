import AWGNWeightedMacroEnergy
import AWGNGeneralDegenerateCanonical

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum IndexedRank OriginData orthogBlocks)

set_option maxHeartbeats 1800000 in
theorem weighted_degenerate_macro_energy {m d f : Nat}
    {V0 : Fin m→Fin d→R} {L} {O : OriginData V0 L} (C : IndexedRank V0 O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V0 i j)) (T : Nat→R)
    (A : Fin 2→CentroidBlock m) (B : CentroidBlock m) (F : Fin f→CentroidBlock m)
    (am : ∀ i,A i∈centroidBlocks C) (bm : B∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (r : CentroidBlock m→Fin (f+1)) (ra : ∀ i,r (A i)=0) (rb : r B=0) (rf : ∀ i,r (F i)=i.succ)
    (α : Nat→Fin 2→R) (ρ : Nat→R) (a0 : ∀ t i,0≤α t i) (a1 : ∀ t,finSum (α t)=1)
    (vf : Fin f→Fin d→R) (fp : ∀ i j,0≤dot (vf i) (vf j))
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u) :
    let Z := centroidCodeScaled X T
    (∀ i,RealConverges (fun t=>dot (vectorMix (coordinates (fun j=>Z t (A j)) (α t)) (Z t B)
      (clippedRayLeft (ρ t)) (clippedRayRight (ρ t))) (Z t (F i))) 0) →
    (∀ i j,RealConverges (fun t=>Z t (F i) j) (vf i j)) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((f+1:Nat):R)*((f+1:Nat):R)-((f+1:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro Z edge fL
  let D : Fin 3→CentroidBlock m := fun i=>Fin.addCases (m:=2) (n:=1) (motive:=fun _=>CentroidBlock m) A (fun _=>B) i
  let src : Fin (f+1)→Fin 3→CentroidBlock m := fun i=>Fin.cases D (fun j _=>F j) i
  let w0 := fun t=>threeClippedWeights (α t) (clippedRayLeft (ρ t)) (clippedRayRight (ρ t))
  let w : Nat→Fin (f+1)→Fin 3→R := fun t i=>Fin.cases (w0 t) (fun _ j=>if j=0 then 1 else 0) i
  have mw t := three_clipped_weights_mass (α t) (clippedRayLeft (ρ t)) (clippedRayRight (ρ t))
    (a0 t) (AwgnFieldToolkit.le_of_lt (clipped_ray_weights (ρ t)).1) (clipped_ray_weights (ρ t)).2.2.1 (a1 t)
    (clipped_ray_weights (ρ t)).2.2.2.1
  have weights t i : (∀ j,0≤w t i j) ∧ finSum (w t i)=1 := by
    refine Fin.cases ?_ (fun j=>?_) i
    · exact mw t
    · change (∀ j : Fin 3,0≤(if j=0 then (1:R) else 0)) ∧ finSum (fun j : Fin 3=>if j=0 then (1:R) else 0)=1
      refine ⟨fun j=>by split <;> grind,AwgnFieldProjection.finSum_single _ _⟩
  have dm j : D j∈centroidBlocks C := by
    refine Fin.addCases (m:=2) (n:=1) ?_ ?_ j
    · intro i; simpa only [D,Fin.addCases_left] using am i
    · intro i; simpa only [D,Fin.addCases_right] using bm
  have dr j : r (D j)=0 := by
    refine Fin.addCases (m:=2) (n:=1) ?_ ?_ j
    · intro i; simpa only [D,Fin.addCases_left] using ra i
    · intro i; simpa only [D,Fin.addCases_right] using rb
  let M := fun t (i : Fin (f+1))=>coordinates (fun j=>Z t (src i j)) (w t i)
  have m0 t : M t 0=vectorMix (coordinates (fun j=>Z t (A j)) (α t)) (Z t B)
      (clippedRayLeft (ρ t)) (clippedRayRight (ρ t)) := by
    have E := general_three_clipped_weights_coordinates
      (fun i : Fin (3+f)=>Fin.addCases (m:=3) (n:=f) (motive:=fun _=>Fin d→R) (fun j=>Z t (D j)) (fun j=>Z t (F j)) i)
      (α t) (clippedRayLeft (ρ t)) (clippedRayRight (ρ t))
    simpa only [M,src,w,w0,Fin.cases_zero,generalThreeAnchor,general_degenerateFirst,general_degenerateThird,
      triA,triB,Fin.addCases_left,D,Fin.addCases_right] using E
  have mf t i : M t i.succ=Z t (F i) := by
    funext j
    change finSum (fun i' : Fin 3=>(if i'=0 then (1:R) else 0)*Z t (F i) j)=_
    have E : (fun i' : Fin 3=>(if i'=0 then (1:R) else 0)*Z t (F i) j)=
        (fun i' : Fin 3=>Z t (F i) j*(if i'=0 then (1:R) else 0)) := by funext i';grind only
    rw [E,AwgnFieldProjection.finSum_scale,AwgnFieldProjection.finSum_single]
    grind only
  let J : Fin (f+1)→Fin (f+1)→R := fun i=>Fin.cases (motive:=fun _=>Fin (f+1)→R)
    (fun _=>0) (fun a j=>Fin.cases 0 (fun b=>dot (vf a) (vf b)) j) i
  have pJ (i j : Fin (f+1)) : 0≤J i j := by
    refine Fin.cases (motive:=fun i=>0≤J i j) ?_ (fun a=>?_) i
    · exact AwgnFieldToolkit.le_refl
    · refine Fin.cases (motive:=fun j=>0≤J a.succ j) ?_ (fun b=>fp a b) j
      exact AwgnFieldToolkit.le_refl
  let Goal := fun i j : Fin (f+1)=>i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (J i j)
  have low (i j : Fin (f+1)) : Goal i j := by
    refine Fin.cases (motive:=fun i=>Goal i j) ?_ (fun a=>?_) i
    · refine Fin.cases (motive:=fun j=>Goal 0 j) ?_ (fun b _=>?_) j
      · exact fun ne=>False.elim (ne rfl)
      · change RealConverges (fun t=>dot (M t 0) (M t b.succ)) 0
        simpa only [m0,mf] using edge b
    · refine Fin.cases (motive:=fun j=>Goal a.succ j) (fun _=>?_) (fun b _=>?_) j
      · change RealConverges (fun t=>dot (M t a.succ) (M t 0)) 0
        have E : (fun t=>dot (M t a.succ) (M t 0))=(fun t=>dot (M t 0) (M t a.succ)) := by funext t;apply dot_comm
        rw [E]
        simpa only [m0,mf] using edge a
      · change RealConverges (fun t=>dot (M t a.succ) (M t b.succ)) (dot (vf a) (vf b))
        simpa only [mf] using limit_dot _ _ _ _ (fL a) (fL b)
  exact weighted_macro_pairs_lower (a:=3) (by decide) C full reg ho X hX T src r
    (fun i=>Fin.cases dr (fun j _=>rf j) i) (fun i=>Fin.cases dm (fun j _=>fm j) i)
    w (fun t i=>(weights t i).1) (fun t i=>(weights t i).2) J
    (fun i j _=>pJ i j) φ φ0 φ1 low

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
