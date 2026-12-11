import AWGNPlanarFiveSelector

namespace AwgnCompletion.PlanarAux
local notation "R" => RatCompletion

def reversed (e : Edge) : Fin 5×Fin 5 := (e.val.2,e.val.1)

theorem positive_edge_strict (e : Edge) : e.val.1<e.val.2 := e.property

theorem edge_val_neq {e f : Edge} (h : e≠f) : e.val≠f.val := fun eq=>h (Subtype.ext eq)

theorem edge_reversed_neq (e f : Edge) : e.val≠reversed f := by
  intro h
  have a : e.val.1=f.val.2 := congrArg Prod.fst h
  have b : e.val.2=f.val.1 := congrArg Prod.snd h
  have H := positive_edge_strict e
  have J := positive_edge_strict f
  rw [a,b] at H
  omega

theorem reversed_edge_neq (e f : Edge) : reversed e≠f.val :=
  fun h=>edge_reversed_neq f e h.symm

theorem reversed_reversed_neq {e f : Edge} (h : e≠f) :
    reversed e≠reversed f := by
  intro eq
  apply edge_val_neq h
  have a : e.val.1=f.val.1 := congrArg Prod.snd eq
  have b : e.val.2=f.val.2 := congrArg Prod.fst eq
  exact Prod.ext a b

theorem three_edges_ordered_nodup {e f g : Edge} (ef : e≠f) (eg : e≠g) (fg : f≠g) :
    [e.val,reversed e,f.val,reversed f,g.val,reversed g].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true,
    or_false, edge_val_neq ef, edge_val_neq eg, edge_val_neq fg,
    edge_reversed_neq, reversed_edge_neq, reversed_reversed_neq ef,
    reversed_reversed_neq eg, reversed_reversed_neq fg, List.nodup_nil, and_true]

/-- Lower bound for the planar auxiliary case of five vectors (not the physical code). -/
theorem planar_five_aux_ordered_energy_at_least_six (z : Fin 5→Point) :
    (6:R)≤orderedTangentEnergy realExp 1 (fun i=>vec (z i)) := by
  obtain ⟨e,f,g,ef,eg,fg,H⟩ := planar_five_select z
  let L : List (Fin 5×Fin 5) := [e.val,reversed e,f.val,reversed f,g.val,reversed g]
  let U := List.ofFn (fun i : Fin 5=>i)
  let val : (Fin 5×Fin 5)→R := fun q=>
    if q.1=q.2 then 0 else realExp (score (z q.1) (z q.2))
  have allMem (q : Fin 5×Fin 5) : q∈listCart U U := by
    apply List.mem_flatMap.mpr
    exact ⟨q.1,List.mem_ofFn.mpr ⟨q.1,rfl⟩,List.mem_map.mpr ⟨q.2,List.mem_ofFn.mpr ⟨q.2,rfl⟩,rfl⟩⟩
  have P := fold_nodup_subset_le L (listCart U U) val
    (three_edges_ordered_nodup ef eg fg) (fun {q} _=>allMem q) (fun q _=>by
      unfold val
      split
      · exact AwgnFieldToolkit.le_refl
      · exact real_exp_nonnegative _)
  have vf (a : Edge) : val a.val=realExp (edgeScore z a) := by
    have n : a.val.1≠a.val.2 := fun e=>by have J:=positive_edge_strict a;omega
    simp [val,n,edgeScore]
  have vr (a : Edge) : val (reversed a)=realExp (edgeScore z a) := by
    have n : a.val.2≠a.val.1 := fun e=>by have J:=positive_edge_strict a;omega
    simpa [val,reversed,n,edgeScore] using congrArg realExp (score_comm (z a.val.2) (z a.val.1))
  simp only [L,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,vf,vr] at P
  have E₁ := real_exp_tangent (edgeScore z e)
  have E₂ := real_exp_tangent (edgeScore z f)
  have E₃ := real_exp_tangent (edgeScore z g)
  change _≤((listCart (List.ofFn _) (List.ofFn _)).map (fun a=>val (a.1,a.2))).foldr (·+·) 0 at P
  rw [cart_fin_sum (fun i : Fin 5=>i) (fun j : Fin 5=>j) (fun i j=>val (i,j))] at P
  have EQ :
      orderedTangentEnergy realExp 1 (fun i=>vec (z i)) =
      AwgnFieldProjection.finSum (fun i=>AwgnFieldProjection.finSum (fun j=>val (i,j))) := by
    unfold orderedTangentEnergy
    simp only [val,vec_dot]
    congr
    funext i
    congr
    funext j
    have O : 1*score (z i) (z j)=score (z i) (z j) := by grind
    rw [O]
  rw [EQ]
  grind

end AwgnCompletion.PlanarAux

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
