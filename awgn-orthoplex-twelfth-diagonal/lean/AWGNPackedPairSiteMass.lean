import AWGNAntipodalPairAlgebra

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm finSum finSum_partition finSum_le finSum_add finSum_nonneg)
open PlanarAux (Edge edgeScore reversed)

noncomputable def pairedSites {r d : Nat} (x y : Fin r→Fin d→R) : Fin (r+r)→Fin d→R :=
  Fin.addCases x y

noncomputable def pairCrossValue {r d : Nat} (φ : R→R) (s : R) (x y : Fin r→Fin d→R)
    (i j : Fin r) : R :=
  φ (s*dot (x i) (x j))+φ (s*dot (x i) (y j))+
    φ (s*dot (y i) (x j))+φ (s*dot (y i) (y j))

theorem pair_cross_value_nonnegative {r d : Nat} (φ : R→R) (s : R)
    (x y : Fin r→Fin d→R) (hφ : ∀ a,0≤φ a) (i j : Fin r) :
    0≤pairCrossValue φ s x y i j := by
  unfold pairCrossValue
  have A := hφ (s*dot (x i) (x j)); have B := hφ (s*dot (x i) (y j))
  have C := hφ (s*dot (y i) (x j)); have D := hφ (s*dot (y i) (y j))
  grind

theorem pair_cross_value_symm {r d : Nat} (φ : R→R) (s : R)
    (x y : Fin r→Fin d→R) (i j : Fin r) :
    pairCrossValue φ s x y i j=pairCrossValue φ s x y j i := by
  unfold pairCrossValue
  rw [dot_comm (x j) (x i),dot_comm (x j) (y i),dot_comm (y j) (x i),dot_comm (y j) (y i)]
  grind

theorem pair_cross_value_lower {r d : Nat} (φ : R→R) (s : R)
    (x y : Fin r→Fin d→R) (hφ : ∀ a,1+a≤φ a) (i j : Fin r) :
    4+4*(s*dot (pairCenter (x i) (y i)) (pairCenter (x j) (y j)))≤pairCrossValue φ s x y i j := by
  unfold pairCrossValue
  obtain ⟨F,G,H,J⟩ := scaled_paired_cross_terms (x i) (y i) (x j) (y j) s
  have A := hφ (s*dot (x i) (x j)); have B := hφ (s*dot (x i) (y j))
  have C := hφ (s*dot (y i) (x j)); have D := hφ (s*dot (y i) (y j))
  grind

theorem pair_cross_masked_le_sites {r d : Nat} (φ : R→R) (s : R)
    (x y : Fin r→Fin d→R) (hφ : ∀ a,0≤φ a) :
    finSum (fun i=>finSum (fun j=>if i=j then 0 else pairCrossValue φ s x y i j))≤
      orderedTangentEnergy φ s (pairedSites x y) := by
  let a (i j : Fin r) := if i=j then 0 else φ (s*dot (x i) (x j))
  let b (i j : Fin r) := if i=j then 0 else φ (s*dot (x i) (y j))
  let c (i j : Fin r) := if i=j then 0 else φ (s*dot (y i) (x j))
  let d' (i j : Fin r) := if i=j then 0 else φ (s*dot (y i) (y j))
  have E : (fun i j=>if i=j then 0 else pairCrossValue φ s x y i j)=
      fun i j=>a i j+b i j+c i j+d' i j := by
    funext i j
    by_cases h : i=j <;> simp [h,a,b,c,d',pairCrossValue] <;> grind
  have EE := congrArg (fun h : Fin r→Fin r→R=>finSum (fun i=>finSum (h i))) E
  rw [EE]
  have F : ∀ i,finSum (fun j=>a i j+b i j+c i j+d' i j)=
      (finSum (a i)+finSum (b i))+(finSum (c i)+finSum (d' i)) := by
    intro i
    simp only [finSum_add]
    grind
  simp only [F,finSum_add]
  unfold orderedTangentEnergy pairedSites
  rw [finSum_partition]
  have ll (i j : Fin r) : (Fin.castAdd r i=Fin.castAdd r j) ↔ i=j := by
    constructor
    · intro h
      have H := congrArg (fun u : Fin (r+r)=>u.val) h
      exact Fin.ext H
    · intro h; rw [h]
  have rr (i j : Fin r) : (Fin.natAdd r i=Fin.natAdd r j) ↔ i=j := by
    constructor
    · intro h
      apply Fin.ext
      have K := congrArg Fin.val h
      change r+i.val=r+j.val at K
      omega
    · intro h; rw [h]
  have lr (i j : Fin r) : Fin.castAdd r i≠Fin.natAdd r j := by
    intro h
    have K := congrArg Fin.val h
    change i.val=r+j.val at K
    omega
  have rl (i j : Fin r) : Fin.natAdd r i≠Fin.castAdd r j := Ne.symm (lr j i)
  simp only [finSum_partition,Fin.addCases_left,Fin.addCases_right,ll,rr,lr,rl,ite_false,finSum_add]
  have L : finSum (fun i=>finSum (b i))≤finSum (fun i=>finSum (fun j=>φ (s*dot (x i) (y j)))) := by
    apply finSum_le
    intro i
    apply finSum_le
    intro j
    by_cases h : i=j
    · simpa [b,h] using hφ (s*dot (x i) (y j))
    · simp [b,h]
  have M : finSum (fun i=>finSum (c i))≤finSum (fun i=>finSum (fun j=>φ (s*dot (y i) (x j)))) := by
    apply finSum_le
    intro i
    apply finSum_le
    intro j
    by_cases h : i=j
    · simpa [c,h] using hφ (s*dot (y i) (x j))
    · simp [c,h]
  have J : finSum (fun i=>finSum (a i))=finSum (fun i=>finSum (fun j=>if i=j then 0 else φ (s*dot (x i) (x j)))) := rfl
  have K : finSum (fun i=>finSum (d' i))=finSum (fun i=>finSum (fun j=>if i=j then 0 else φ (s*dot (y i) (y j)))) := rfl
  grind

theorem three_centroid_edges_bound_paired_sites {d : Nat} (φ : R→R) (s : R)
    (x y : Fin 5→Fin d→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    {e f g : Edge} (ef : e≠f) (eg : e≠g) (fg : f≠g) :
    let c := fun i=>pairCenter (x i) (y i)
    let z := dot (c e.val.1) (c e.val.2)+dot (c f.val.1) (c f.val.2)+dot (c g.val.1) (c g.val.2)
    24+8*(s*z)≤orderedTangentEnergy φ s (pairedSites x y) := by
  intro c z
  let L : List (Fin 5×Fin 5) := [e.val,reversed e,f.val,reversed f,g.val,reversed g]
  let val : (Fin 5×Fin 5)→R := fun p=>if p.1=p.2 then 0 else pairCrossValue φ s x y p.1 p.2
  let U := List.ofFn (fun i : Fin 5=>i)
  have mem (q : Fin 5×Fin 5) : q∈listCart U U := by
    apply List.mem_flatMap.mpr
    exact ⟨q.1,List.mem_ofFn.mpr ⟨q.1,rfl⟩,List.mem_map.mpr ⟨q.2,List.mem_ofFn.mpr ⟨q.2,rfl⟩,rfl⟩⟩
  have P := fold_nodup_subset_le L (listCart U U) val
    (PlanarAux.three_edges_ordered_nodup ef eg fg) (fun {q} _=>mem q)
    (fun q _=>by
      unfold val
      split
      · exact AwgnFieldToolkit.le_refl
      · exact pair_cross_value_nonnegative φ s x y hφ0 _ _)
  have vf (a : Edge) : val a.val=pairCrossValue φ s x y a.val.1 a.val.2 := by
    have n : a.val.1≠a.val.2 := fun e=>by have J:=PlanarAux.positive_edge_strict a;omega
    simp [val,n]
  have vr (a : Edge) : val (reversed a)=pairCrossValue φ s x y a.val.1 a.val.2 := by
    have n : a.val.2≠a.val.1 := fun e=>by have J:=PlanarAux.positive_edge_strict a;omega
    simpa [val,reversed,n] using pair_cross_value_symm φ s x y a.val.2 a.val.1
  simp only [L,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,vf,vr] at P
  change _≤((listCart (List.ofFn _) (List.ofFn _)).map (fun a=>val (a.1,a.2))).foldr (·+·) 0 at P
  rw [cart_fin_sum (fun i : Fin 5=>i) (fun j : Fin 5=>j) (fun i j=>val (i,j))] at P
  have A := pair_cross_value_lower φ s x y hφ1 e.val.1 e.val.2
  have B := pair_cross_value_lower φ s x y hφ1 f.val.1 f.val.2
  have C := pair_cross_value_lower φ s x y hφ1 g.val.1 g.val.2
  have H := pair_cross_masked_le_sites φ s x y hφ0
  change finSum (fun i=>finSum (fun j=>val (i,j)))≤_ at H
  dsimp [z,c]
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
