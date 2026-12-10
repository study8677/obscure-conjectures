import AWGNBoundedPlanarCentroids
import AWGNPackedPairSiteMass

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot basisVec)
open AwgnBisection (StrictSteps strict_steps_mono strict_steps_ge_id)

theorem physical_fourth_diagonal_convergent_scaled_midpoints
    (x y : Nat→Fin 5→Fin (5+2)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (hT0 : ∀ n,0<T n)
    (hu : ∀ n i,dot (x n i) (x n i)=dot (y n i) (y n i))
    (cap : ∀ n i j,i≠j→
      (T n*T n)*dot (x n i) (x n j)≤K ∧ (T n*T n)*dot (x n i) (y n j)≤K ∧
      (T n*T n)*dot (y n i) (x n j)≤K ∧ (T n*T n)*dot (y n i) (y n j)≤K)
    (v : Fin 5→Fin (5+2)→R)
    (hv : ∀ i k,RealConverges (fun n=>T n*pairCenter (x n i) (y n i) k) (v i k))
    (ha : ∀ j k, RealConverges (fun n=>pairAxis (x n j) (y n j) k)
      (basisVec (Fin.castAdd 2 j) k))
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ n,N≤n→
      24-ε≤orderedTangentEnergy φ (T n*T n) (pairedSites (x n) (y n)) := by
  obtain ⟨e,f,g,ef,eg,fg,H⟩ := bounded_planar_centroids_three_selected
    x y T K hT hT0 hu cap v hv ha
  intro ε hε
  obtain ⟨N,J⟩ := H (ε/8) (by grind)
  refine ⟨N,fun n hn=>?_⟩
  have A := J n hn
  have B := three_centroid_edges_bound_paired_sites φ (T n*T n) (x n) (y n) hφ0 hφ1 ef eg fg
  dsimp at B
  grind

theorem bounded_cube_subsequence {d : Nat} (x : Nat→Fin d→R) (B : R)
    (hB : 0<B) (h : ∀ n i,-B≤x n i ∧ x n i≤B) :
    ∃ s : Nat→Nat, StrictSteps s ∧ ∃ y : Fin d→R,∀ i,RealConverges (fun n=>x (s n) i) (y i) := by
  let z := fun n i=>x n i/B
  have hbne : B≠0 := by grind
  have E n i : z n i*B=x n i := AwgnFieldToolkit.div_mul_cancel hbne
  have J n i : -(1:R)≤z n i ∧ z n i≤1 := by
    have L := (h n i).1
    have U := (h n i).2
    constructor
    · by_cases a : -(1:R)≤z n i
      · exact a
      · have Q := AwgnFieldToolkit.mul_pos (show 0< -(1:R)-z n i by grind) hB
        have P := E n i
        grind
    · by_cases a : z n i≤1
      · exact a
      · have Q := AwgnFieldToolkit.mul_pos (show 0<z n i-1 by grind) hB
        have P := E n i
        grind
  obtain ⟨s,hs,y,hy⟩ := unit_cube_sequential_compactness z J
  refine ⟨s,hs,fun i=>y i*B,fun i=>?_⟩
  have K := limit_mul _ _ _ _ (hy i) (limit_const B)
  have P : (fun n=>z (s n) i*B)=(fun n=>x (s n) i) := funext (fun n=>E (s n) i)
  rwa [P] at K

theorem box_array_subsequence {m d : Nat} (x : Nat→Fin m→Fin d→R) (B : R)
    (hB : 0<B) (h : ∀ n i j,-B≤x n i j ∧ x n i j≤B) :
    ∃ s : Nat→Nat,StrictSteps s ∧ ∃ y : Fin m→Fin d→R,
      ∀ i j,RealConverges (fun n=>x (s n) i j) (y i j) := by
  induction m with
  | zero =>
    refine ⟨id,(fun n=>Nat.lt_succ_self n),Fin.elim0,?_⟩
    intro i
    exact Fin.elim0 i
  | succ m ih =>
    let head := fun n j=>x n 0 j
    obtain ⟨a,ha,A,HA⟩ := bounded_cube_subsequence head B hB (fun n j=>h n 0 j)
    let tail : Nat→Fin m→Fin d→R := fun n i=>x (a n) i.succ
    obtain ⟨b,hb,V,HV⟩ := ih tail (fun n i j=>h (a n) i.succ j)
    refine ⟨fun n=>a (b n),?_,Fin.cases A V,?_⟩
    · intro n
      have h0 := hb n
      have h1 := strict_steps_mono a ha (b n+1) (b (n+1)) (by omega)
      exact Nat.lt_of_lt_of_le (ha (b n)) h1
    · intro i
      refine Fin.cases ?_ HV i
      intro j ε he
      obtain ⟨N,H⟩ := HA j ε he
      refine ⟨N,?_⟩
      intro n hn
      exact H (b n) (Nat.le_trans hn (strict_steps_ge_id b hb n))

/-- The physical lower bound for five paired code blocks with uniformly bounded
square-root-scale midpoints. Coordinates are fixed so the limiting axes are canonical. -/
theorem physical_fourth_diagonal_bounded_scaled_midpoints
    (x y : Nat→Fin 5→Fin (5+2)→R) (T : Nat→R) (K B : R)
    (hT : DivergesPositively T) (hT0 : ∀ n,0<T n)
    (hu : ∀ n i,dot (x n i) (x n i)=dot (y n i) (y n i))
    (cap : ∀ n i j,i≠j→
      (T n*T n)*dot (x n i) (x n j)≤K ∧ (T n*T n)*dot (x n i) (y n j)≤K ∧
      (T n*T n)*dot (y n i) (x n j)≤K ∧ (T n*T n)*dot (y n i) (y n j)≤K)
    (hB : 0<B)
    (hb : ∀ n i k, -B≤T n*pairCenter (x n i) (y n i) k ∧ T n*pairCenter (x n i) (y n i) k≤B)
    (ha : ∀ j k, RealConverges (fun n=>pairAxis (x n j) (y n j) k)
      (basisVec (Fin.castAdd 2 j) k))
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ n,N≤n→
      24-ε≤orderedTangentEnergy φ (T n*T n) (pairedSites (x n) (y n)) := by
  classical
  intro ε he
  let F := fun n=>orderedTangentEnergy φ (T n*T n) (pairedSites (x n) (y n))
  by_cases h : ∃ N,∀ n,N≤n→24-ε≤F n
  · exact h
  · exfalso
    have J (N : Nat) : ∃ n,N≤n ∧ F n<24-ε := by
      by_cases Q : ∃ n,N≤n ∧ F n<24-ε
      · exact Q
      · apply False.elim
        apply h
        refine ⟨N,fun n hn=>?_⟩
        by_cases b : 24-ε≤F n
        · exact b
        · exact False.elim (Q ⟨n,hn,by grind⟩)
    let s := fun n=>Classical.choose (J n)
    have ss n := (Classical.choose_spec (J n)).1
    have hbad n : F (s n)<24-ε := (Classical.choose_spec (J n)).2
    let w := fun n i k=>T (s n)*pairCenter (x (s n) i) (y (s n) i) k
    obtain ⟨p,hp,v,hv⟩ := box_array_subsequence w B hB (fun n i k=>hb (s n) i k)
    let q := fun n=>s (p n)
    have hq n : n≤q n := Nat.le_trans (strict_steps_ge_id p hp n) (ss (p n))
    have hdiv : DivergesPositively (fun n=>T (q n)) := by
      intro M
      obtain ⟨N,H⟩ := hT M
      exact ⟨N,fun n hn=>H _ (Nat.le_trans hn (hq n))⟩
    have ha' j k : RealConverges (fun n=>pairAxis (x (q n) j) (y (q n) j) k)
        (basisVec (Fin.castAdd 2 j) k) := by
      intro δ hd
      obtain ⟨N,H⟩ := ha j k δ hd
      exact ⟨N,fun n hn=>H _ (Nat.le_trans hn (hq n))⟩
    obtain ⟨N,H⟩ := physical_fourth_diagonal_convergent_scaled_midpoints
      (fun n=>x (q n)) (fun n=>y (q n)) (fun n=>T (q n)) K hdiv
      (fun n=>hT0 (q n)) (fun n=>hu (q n)) (fun n=>cap (q n))
      v hv ha' φ hφ0 hφ1 (ε/2) (by grind)
    have P := H N (Nat.le_refl _)
    change 24-ε/2≤F (q N) at P
    have A := hbad (p N)
    change F (q N)<24-ε at A
    grind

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
