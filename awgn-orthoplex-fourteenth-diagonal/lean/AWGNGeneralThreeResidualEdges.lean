import AWGNGeneralPhysicalOppositeDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum dot_comm dot_coordinates)

def generalThreeAnchor {f : Nat} (i : Fin 3) : Fin (3+f) := Fin.castAdd f i
def generalThreeResidual {f : Nat} (i : Fin f) : Fin (3+f) := Fin.natAdd 3 i
def generalThreeRetract {f : Nat} (i : Fin (3+f)) : Fin (f+1) :=
  Fin.addCases (motive:=fun _=>Fin (f+1)) (fun _ : Fin 3=>0) (fun i : Fin f=>i.succ) i

theorem general_three_ne_residual {f : Nat} (i : Fin 3) (j : Fin f) :
    generalThreeAnchor i≠generalThreeResidual j := by
  intro E
  have J := congrArg Fin.val E
  change i.val=3+j.val at J
  omega

theorem general_three_weighted_residual_edges_nonnegative_lower {d f : Nat}
    (x y : Nat→Fin (3+f)→Fin d→R) (T : Nat→R) (α : Nat→Fin 3→R)
    (hα : ∀ t i,0≤α t i) (hm : ∀ t,finSum (α t)=1)
    (q : Fin f→Fin f→R) (hq : ∀ i j,0≤q i j)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    let X := fun t=>scaledCenter (x t) (y t) (T t)
    let A := fun t=>coordinates (fun i=>X t (generalThreeAnchor i)) (α t)
    (∀ r : Fin f,RealConverges (fun t=>dot (A t) (X t (generalThreeResidual r))) 0)→
    (∀ i j : Fin f,RealConverges (fun t=>dot (X t (generalThreeResidual i)) (X t (generalThreeResidual j))) (q i j))→
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((f+1:Nat):R)*((f+1:Nat):R)-((f+1:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  intro X A hc hh
  classical
  have pick (t : Nat) (r : Fin f) : ∃ i : Fin 3,dot (A t) (X t (generalThreeResidual r))≤
      dot (X t (generalThreeAnchor i)) (X t (generalThreeResidual r)) := by
    obtain ⟨i,H⟩ := weighted_finite_average_has_a_maximum (α t)
      (fun i=>dot (X t (generalThreeAnchor i)) (X t (generalThreeResidual r))) (by decide) (hα t) (hm t)
    refine ⟨i,?_⟩
    change dot (coordinates (fun i=>X t (generalThreeAnchor i)) (α t)) (X t (generalThreeResidual r))≤_
    rw [dot_comm,dot_coordinates]
    have eq : (fun i=>α t i*dot (X t (generalThreeResidual r)) (X t (generalThreeAnchor i)))=
        (fun i=>α t i*dot (X t (generalThreeAnchor i)) (X t (generalThreeResidual r))) := by
      funext i
      rw [dot_comm (X t (generalThreeResidual r))]
    rwa [eq]
  let a := fun t r=>generalThreeAnchor (f:=f) (Classical.choose (pick t r))
  let g (t : Nat) (i j : Fin (f+1)) : R := Fin.cases
    (Fin.cases 0 (fun j=>dot (A t) (X t (generalThreeResidual j))) j)
    (fun i=>Fin.cases (dot (A t) (X t (generalThreeResidual i)))
      (fun j=>dot (X t (generalThreeResidual i)) (X t (generalThreeResidual j))) j) i
  let m (t : Nat) (i j : Fin (f+1)) : Fin (3+f)×Fin (3+f) := Fin.cases
    (Fin.cases (generalThreeAnchor 0,generalThreeAnchor 0) (fun j=>(a t j,generalThreeResidual j)) j)
    (fun i=>Fin.cases (generalThreeResidual i,a t i) (fun j=>(generalThreeResidual i,generalThreeResidual j)) j) i
  let Q (i j : Fin (f+1)) : R := Fin.cases 0 (fun i=>Fin.cases 0 (q i) j) i
  have Q0 (i j : Fin (f+1)) : 0≤Q i j := by
    refine Fin.cases ?_ (fun r=>?_) i
    · exact AwgnFieldToolkit.le_refl
    · exact Fin.cases AwgnFieldToolkit.le_refl (hq r) j
  have cv (i j : Fin (f+1)) : RealConverges (fun t=>g t i j) (Q i j) := by
    refine Fin.cases ?_ (fun r=>?_) i
    · refine Fin.cases ?_ (fun j=>?_) j
      · exact limit_const 0
      · simpa [g,Q] using hc j
    · refine Fin.cases ?_ (fun s=>?_) j
      · simpa [g,Q] using hc r
      · simpa [g,Q] using hh r s
  have rt (t : Nat) (i j : Fin (f+1)) :
      generalThreeRetract (m t i j).1=i ∧ generalThreeRetract (m t i j).2=j := by
    refine Fin.cases ?_ (fun _=>?_) i <;> refine Fin.cases ?_ (fun _=>?_) j <;>
      simp [m,a,generalThreeRetract,generalThreeAnchor,generalThreeResidual]
  have lower (t : Nat) (i j : Fin (f+1)) (ne : i≠j) :
      g t i j ≤ dot (X t (m t i j).1) (X t (m t i j).2) := by
    refine Fin.cases (fun ne=>?_) (fun r ne=>?_) i ne
    · refine Fin.cases (fun eq=>False.elim (eq rfl)) (fun j _=>?_) j ne
      exact Classical.choose_spec (pick t j)
    · refine Fin.cases (fun _=>?_) (fun _ _=>?_) j ne
      · simpa [g,m,a,dot_comm] using Classical.choose_spec (pick t r)
      · exact AwgnFieldToolkit.le_refl
  let I := List.finRange (f+1)
  let L := withinList I
  have Dup := within_oriented_unique I (List.nodup_finRange (f+1))
  have Ne (e : Fin (f+1)×Fin (f+1)) (em : e∈L) : e.1≠e.2 :=
    (within_pair_mem I e em).2.2 (List.nodup_finRange (f+1))
  have LC : 2*L.length+(f+1)=(f+1)*(f+1) := by
    simpa [I,L] using within_list_count I
  have CR := congrArg (fun a : Nat=>(a:R)) LC
  rw [natr_add,natr_mul,natr_mul] at CR
  have Bcount : 4*(((f+1:Nat):R)*((f+1:Nat):R)-((f+1:Nat):R))≤8*(L.length:R) := by grind
  let F := fun t (e : Fin (f+1)×Fin (f+1))=>g t e.1 e.2
  let Qe := fun e : Fin (f+1)×Fin (f+1)=>Q e.1 e.2
  have V := limit_fixed_list_fold L F Qe (fun e _=>cv e.1 e.2)
  have Nonneg : 0≤(L.map Qe).foldr (·+·) 0 :=
    PlanarAux.planar_fold_nonneg L _ (fun e _=>Q0 e.1 e.2)
  intro ε he
  obtain ⟨N,H⟩ := V (ε/8) (by grind)
  refine ⟨N,fun t ht=>?_⟩
  let h := fun e : Fin (f+1)×Fin (f+1)=>m t e.1 e.2
  let G := fun e : Fin (3+f)×Fin (3+f)=>dot (X t e.1) (X t e.2)
  have hd := no_mixed_orientation_edge_retraction L h generalThreeRetract (fun e=>rt t e.1 e.2) Dup
  have hne (e : Fin (3+f)×Fin (3+f)) (em : e∈L.map h) : e.1≠e.2 := by
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp em
    intro E
    have J := rt t q.1 q.2
    exact Ne q qm (J.1.symm.trans ((congrArg generalThreeRetract E).trans J.2))
  have Bound := selected_centroid_edge_list_bound_paired_sites φ (T t*T t) (x t) (y t) hφ0 hφ1
    (L.map h) hd hne
  have E : G=(fun e=> (T t*T t)*dot (pairCenter (x t e.1) (y t e.1))
    (pairCenter (x t e.2) (y t e.2))) :=
    funext (fun e=>scale_center_dot (x t) (y t) (T t) e.1 e.2)
  dsimp only at Bound
  rw [←E,List.length_map,List.map_map] at Bound
  have A := le_fold_scores_by_terms L (F t) (G ∘ h) 0
    (fun e em=>by have J := lower t e.1 e.2 (Ne e em); dsimp [F,G,h]; grind)
  have P := (H t ht).2
  grind

theorem general_three_weighted_residual_edges_lower {d f : Nat}
    (x y : Nat→Fin (3+f)→Fin d→R) (T : Nat→R) (α : Nat→Fin 3→R)
    (hα : ∀ t i,0≤α t i) (hm : ∀ t,finSum (α t)=1)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    let X := fun t=>scaledCenter (x t) (y t) (T t)
    let A := fun t=>coordinates (fun i=>X t (generalThreeAnchor i)) (α t)
    (∀ r : Fin f,RealConverges (fun t=>dot (A t) (X t (generalThreeResidual r))) 0)→
    (∀ i j : Fin f,RealConverges (fun t=>dot (X t (generalThreeResidual i)) (X t (generalThreeResidual j))) 0)→
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((f+1:Nat):R)*((f+1:Nat):R)-((f+1:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) :=
  general_three_weighted_residual_edges_nonnegative_lower x y T α hα hm
    (fun _ _=>0) (fun _ _=>AwgnFieldToolkit.le_refl) φ hφ0 hφ1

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
