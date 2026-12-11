import AWGNEighthTargetDotEnergy
import AWGNTargetMacroLimitEdges

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks)

set_option maxHeartbeats 1800000 in
theorem eighth_exterior_three_site_edge_routes_energy {m d k : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A B : Fin 3→CentroidBlock m) (F : Fin k→CentroidBlock m)
    (am : ∀ i,A i∈centroidBlocks C) (bm : ∀ i,B i∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (r : CentroidBlock m→Fin (k+2)) (ra : ∀ i,r (A i)=0)
    (rb : ∀ i,r (B i)=(0:Fin (k+1)).succ) (rf : ∀ i,r (F i)=i.succ.succ)
    (α β : Nat→Fin 3→R) (α0 : ∀ t i,0≤α t i) (β0 : ∀ t i,0≤β t i)
    (α1 : ∀ t,finSum (α t)=1) (β1 : ∀ t,finSum (β t)=1)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    let z := centroidCodeScaled X T
    let U := fun t=>coordinates (fun i=>z t (A i)) (α t)
    let V := fun t=>coordinates (fun i=>z t (B i)) (β t)
    (HasTargetDotEdges (k+1) (fun t=>Fin.cases (U t) (Fin.cases (V t) (fun i=>z t (F i)))) ∨
      HasTargetDotEdges (k+1) (fun t=>Fin.cases (U t) (fun i=>z t (F i))) ∨
      HasTargetDotEdges (k+1) (fun t=>Fin.cases (V t) (fun i=>z t (F i)))) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((k+1:Nat):R))*(((k+1:Nat):R))-((k+1:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro z U0 V0 e
  let fold : Fin (k+2)→Fin (k+1) := Fin.cases 0 (Fin.cases 0 Fin.succ)
  let rt := fun x=>fold (r x)
  have rA i : rt (A i)=0 := by unfold rt;rw [ra];rfl
  have rB i : rt (B i)=0 := by unfold rt;rw [rb];rfl
  have rF i : rt (F i)=i.succ := by unfold rt;rw [rf];rfl
  rcases e with edges|ea|eb
  · let src : Fin (k+2)→Fin 3→CentroidBlock m := Fin.cases A (Fin.cases B (fun i _=>F i))
    let wt : Nat→Fin (k+2)→Fin 3→R := fun t=>Fin.cases (α t) (Fin.cases (β t) (fun _=>Fin.cases 1 (fun _=>0)))
    have ret (i : Fin (k+2)) j : r (src i j)=i := Fin.cases (ra j) (fun i=>Fin.cases (rb j) (fun i=>rf i) i) i
    have mem i j : src i j∈centroidBlocks C := Fin.cases (am j) (fun i=>Fin.cases (bm j) (fun i=>fm i) i) i
    have w0' t i j : 0≤wt t i j := Fin.cases (α0 t j) (fun i=>Fin.cases (β0 t j)
      (fun _=>Fin.cases (show (0:R)≤1 by grind only) (fun _=>AwgnFieldToolkit.le_refl) j) i) i
    have w1' t i : finSum (wt t i)=1 := by
      refine Fin.cases (α1 t) (fun i=>?_) i
      refine Fin.cases (β1 t) (fun _=>?_) i
      change finSum (Fin.cases (1:R) (fun _ : Fin 2=>0))=1
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
      change (1:R)+(0+(0+0))=1
      grind only
    let U := fun t=>coordinates (fun i=>z t (A i)) (α t)
    let V := fun t=>coordinates (fun i=>z t (B i)) (β t)
    let M : Nat→Fin (k+2)→Fin d→R := fun t=>Fin.cases (U t) (Fin.cases (V t) (fun i=>z t (F i)))
    have eq t i : coordinates (fun j=>centroidCodeScaled X T t (src i j)) (wt t i)=M t i := by
      refine Fin.cases rfl (fun i=>?_) i
      refine Fin.cases rfl (fun i=>?_) i
      funext l
      unfold coordinates
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
      change (1:R)*z t (F i) l+(0*z t (F i) l+(0*z t (F i) l+0))=z t (F i) l
      grind only
    exact target_dot_edges_physical_energy (by decide : 0<3) C hfull reg ho X hX T src r ret mem wt w0' w1'
      φ φ0 φ1 (by simpa only [eq] using edges)
  · exact target_macro_limit_edges_energy C hfull reg ho X hX T A F am fm rt rA rF α α0 α1 φ φ0 φ1 ea
  · exact target_macro_limit_edges_energy C hfull reg ho X hX T B F bm fm rt rB rF β β0 β1 φ φ0 φ1 eb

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
