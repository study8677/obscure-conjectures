import AWGNFourRayCrossClassification

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates dot_comm dot_coordinates finSum)

def crossLeft (i : Fin 2) : Fin 5 := Fin.castAdd 3 i
def crossRight (i : Fin 2) : Fin 5 := ⟨i.val+2,by omega⟩
def crossResidual : Fin 5 := 4

def crossPairList (a b c d : Fin 2) : List (Fin 5×Fin 5) :=
  [(crossLeft a,crossRight b),(crossLeft c,crossResidual),(crossRight d,crossResidual)]

theorem cross_pair_list_ok (a b c d : Fin 2) :
    NoMixedOrientation (crossPairList a b c d) ∧
    ∀ e∈crossPairList a b c d,e.1≠e.2 := by
  have LR i j : crossLeft i≠crossRight j := by
    intro H
    have E := congrArg Fin.val H
    change i.val=j.val+2 at E
    omega
  have LZ i : crossLeft i≠crossResidual := by
    intro H
    have E := congrArg Fin.val H
    change i.val=4 at E
    omega
  have RZ i : crossRight i≠crossResidual := by
    intro H
    have E := congrArg Fin.val H
    change i.val+2=4 at E
    omega
  constructor
  · unfold NoMixedOrientation crossPairList
    simp only [List.pairwise_cons,List.Pairwise.nil,List.mem_cons,List.not_mem_nil,or_false]
    grind
  · intro e H
    simp only [crossPairList,List.mem_cons,List.not_mem_nil,or_false] at H
    rcases H with H|H|H <;> subst e
    · exact LR a b
    · exact LZ c
    · exact RZ d

theorem weighted_centroid_dot_has_pair {r s d : Nat}
    (X : Fin r→Fin d→R) (Y : Fin s→Fin d→R) (α : Fin r→R) (β : Fin s→R)
    (hr : 0<r) (hs : 0<s) (hα : ∀ i,0≤α i) (hβ : ∀ j,0≤β j)
    (mα : finSum α=1) (mβ : finSum β=1) :
    ∃ i j,dot (coordinates X α) (coordinates Y β)≤dot (X i) (Y j) := by
  obtain ⟨i,hi⟩ := weighted_finite_average_has_a_maximum α
    (fun i=>dot (coordinates Y β) (X i)) hr hα mα
  rw [←dot_coordinates,dot_comm (coordinates Y β) (coordinates X α)] at hi
  obtain ⟨j,hj⟩ := weighted_finite_average_has_a_maximum β
    (fun j=>dot (X i) (Y j)) hs hβ mβ
  rw [←dot_coordinates] at hj
  rw [dot_comm (coordinates Y β) (X i)] at hi
  exact ⟨i,j,AwgnFieldToolkit.le_trans hi hj⟩

theorem weighted_centroid_dot_has_anchor {r d : Nat}
    (X : Fin r→Fin d→R) (Y : Fin d→R) (α : Fin r→R)
    (hr : 0<r) (hα : ∀ i,0≤α i) (mα : finSum α=1) :
    ∃ i,dot (coordinates X α) Y≤dot (X i) Y := by
  obtain ⟨i,hi⟩ := weighted_finite_average_has_a_maximum α
    (fun i=>dot Y (X i)) hr hα mα
  rw [←dot_coordinates,dot_comm Y (coordinates X α),dot_comm Y (X i)] at hi
  exact ⟨i,hi⟩

theorem physical_four_ray_edges_lower {d : Nat}
    (x y : Nat→Fin 5→Fin d→R) (T : Nat→R) (α β : Nat→Fin 2→R)
    (hα : ∀ t i,0≤α t i) (hβ : ∀ t j,0≤β t j)
    (mα : ∀ t,finSum (α t)=1) (mβ : ∀ t,finSum (β t)=1)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    let X := fun t=>scaledCenter (x t) (y t) (T t)
    let A := fun t=>coordinates (fun i=>X t (crossLeft i)) (α t)
    let B := fun t=>coordinates (fun i=>X t (crossRight i)) (β t)
    (RealConverges (fun t=>dot (A t) (B t)) 0)→
    (RealConverges (fun t=>dot (A t) (X t crossResidual)) 0)→
    (RealConverges (fun t=>dot (B t) (X t crossResidual)) 0)→
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→24-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  intro X A B ab az bz ε he
  have L := limit_add _ _ _ _ (limit_add _ _ _ _ ab az) bz
  rw [show (0:R)+0+0=0 by grind] at L
  obtain ⟨N,H⟩ := L (ε/8) (by grind)
  refine ⟨N,fun t ht=>?_⟩
  obtain ⟨a,b,J⟩ := weighted_centroid_dot_has_pair
    (fun i=>X t (crossLeft i)) (fun j=>X t (crossRight j)) (α t) (β t)
    (by decide) (by decide) (hα t) (hβ t) (mα t) (mβ t)
  obtain ⟨c,P⟩ := weighted_centroid_dot_has_anchor (fun i=>X t (crossLeft i))
    (X t crossResidual) (α t) (by decide) (hα t) (mα t)
  obtain ⟨d,Q⟩ := weighted_centroid_dot_has_anchor (fun i=>X t (crossRight i))
    (X t crossResidual) (β t) (by decide) (hβ t) (mβ t)
  have ⟨no,diag⟩ := cross_pair_list_ok a b c d
  have bound := selected_centroid_edge_list_bound_paired_sites φ (T t*T t) (x t) (y t) hφ0 hφ1 _ no diag
  have E i j := scale_center_dot (x t) (y t) (T t) i j
  rw [E] at J P Q
  have A₀ := (H t ht).2
  change 0-(dot (A t) (B t)+dot (A t) (X t crossResidual)+dot (B t) (X t crossResidual))<ε/8 at A₀
  simp only [crossPairList,List.length_cons,List.length_nil,List.map_cons,List.map_nil,
    List.foldr_cons,List.foldr_nil,show (0+1+1+1:Nat)=3 by decide] at bound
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
