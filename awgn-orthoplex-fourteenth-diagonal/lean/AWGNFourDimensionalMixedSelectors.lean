import AWGNTargetMacroLimitEdges
import AWGNPolarProjectionDominance
import AWGNGeneralHalfspaceProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)

theorem finite_selector_lift_target {d n k : Nat}
    (M : Nat→Fin d→R) (F : Nat→Fin n→Fin d→R)
    (E : List (Fin n×Fin n)) (count : k*(k-1)≤2*E.length)
    (dup : NoMixedOrientation E) (ne : ∀ e∈E,e.1≠e.2) (scores : Fin n×Fin n→R)
    (fl : ∀ e∈E,RealConverges (fun t=>dot (F t e.1) (F t e.2)) (scores e))
    (sum : 0≤realListSum E scores) :
    TargetMacroLimitEdges k M F := by
  let push := fun x : Fin n×Fin n=>(x.1.succ,x.2.succ)
  let G := E.map push
  have GD : NoMixedOrientation G := by
    apply List.pairwise_map.mpr
    apply dup.imp
    intro x y H
    constructor
    · intro H'
      apply H.1
      exact Prod.ext (Fin.succ_inj.mp (congrArg Prod.fst H')) (Fin.succ_inj.mp (congrArg Prod.snd H'))
    · intro H'
      apply H.2
      exact Prod.ext (Fin.succ_inj.mp (congrArg Prod.fst H')) (Fin.succ_inj.mp (congrArg Prod.snd H'))
  -- The only scored indices are successors; define all other values by cases.
  let S : Fin (n+1)×Fin (n+1)→R := fun e=>Fin.cases 0
    (fun i=>Fin.cases 0 (fun j=>scores (i,j)) e.2) e.1
  refine ⟨G,by simpa only [G,List.length_map] using count,GD,?_,S,?_,?_⟩
  · intro x xG
    obtain ⟨i,im,rfl⟩ := List.mem_map.mp xG
    exact fun eq=>ne i im (Fin.succ_inj.mp eq)
  · intro x xG
    obtain ⟨i,im,rfl⟩ := List.mem_map.mp xG
    exact fl i im
  · simpa only [G,realListSum,List.map_map,Function.comp_def,push,S,Fin.cases_succ] using sum

theorem bounded_macro_three_space_halfspace_selector {d n : Nat}
    (U : Nat→Fin d→R) (F : Nat→Fin n→Fin d→R)
    (x : Fin d→R) (z : Fin n→Fin d→R)
    (q : Fin 3→R) (qpos : 0<dot q q)
    (b : Fin (n+1)→Fin 3→R)
    (pres : ∀ i j,dot (b i) (b j)=dot (Fin.cases x z i) (Fin.cases x z j))
    (side : ∀ i,0≤dot q (b i))
    (lim : ∀ i j,RealConverges (fun t=>F t i j) (z i j))
    (cross : ∀ i,RealConverges (fun t=>dot (U t) (F t i)) (dot x (z i))) :
    TargetMacroLimitEdges (n-1) U F := by
  have all : ∀ (i : Fin (n+1)),i∈List.finRange (n+1)→0≤dot q (b i) := fun i _=>side i
  obtain ⟨y,P⟩ := halfspace_projection_dot_le b (List.finRange (n+1)) q qpos all
  obtain ⟨E,C,D,N,mem,S⟩ := all_dimensions_pair_selector y (List.finRange (n+1)) (List.nodup_finRange _)
  have Ecat : (n+1)-2=n-1 := by omega
  rw [List.length_finRange,Ecat] at C
  let Z : Fin (n+1)→Fin d→R := Fin.cases x z
  refine ⟨E,C,D,N,fun e=>dot (Z e.1) (Z e.2),?_,?_⟩
  · intro a aE
    have no := N a aE
    rcases a with ⟨i,j⟩
    revert no
    refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
    · exact fun H=>False.elim (H rfl)
    · intro _;exact cross j
    · intro _;simpa only [Z,Fin.cases_succ,Fin.cases_zero,dot_comm (F _ i) (U _),dot_comm (z i) x] using cross i
    · intro _;exact limit_dot _ _ _ _ (lim i) (lim j)
  · apply AwgnFieldToolkit.le_trans S
    apply real_list_sum_mono
    intro a aE
    have Q := P _ (mem _ aE).1 _ (mem _ aE).2
    rwa [pres] at Q

theorem divergent_macro_two_polar_three_space_selector {d n : Nat}
    (U : Nat→Fin d→R) (F : Nat→Fin n→Fin d→R)
    (z : Fin n→Fin d→R) (b : Fin n→Fin 3→R)
    (pres : ∀ i j,dot (b i) (b j)=dot (z i) (z j))
    (lim : ∀ i j,RealConverges (fun t=>F t i j) (z i j))
    (W : Fin 2→Fin 3→R) (wi : CoordinateIndependent W)
    (wn : ∀ i j,i≠j→dot (W i) (W j)≤0)
    (pol : ∀ i j,dot (W i) (b j)≤0) :
    TargetMacroLimitEdges (n-1) U F := by
  obtain ⟨y,Y⟩ := polar_projection_compress_dominance (p:=2) (d:=1) W wi wn b pol
  obtain ⟨E,C,D,N,_,S⟩ := all_dimensions_pair_selector y (List.finRange n) (List.nodup_finRange _)
  rw [List.length_finRange] at C
  apply finite_selector_lift_target U F E C D N (fun e=>dot (z e.1) (z e.2))
    (fun e _=>limit_dot _ _ _ _ (lim e.1) (lim e.2))
  apply AwgnFieldToolkit.le_trans S
  apply real_list_sum_mono
  intro e _
  have h := Y e.1 e.2
  rwa [pres] at h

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
