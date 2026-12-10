import AWGNSingletonMixedLimitSelector
import AWGNSelectedMacroEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks)

def TargetMacroLimitEdges {d n : Nat} (k : Nat)
    (U : Nat→Fin d→R) (F : Nat→Fin n→Fin d→R) : Prop :=
  ∃ E : List (Fin (n+1)×Fin (n+1)), k*(k-1)≤2*E.length ∧
    NoMixedOrientation E ∧ (∀ x∈E,x.1≠x.2) ∧
    ∃ V : Fin (n+1)×Fin (n+1)→R,
      let M : Nat→Fin (n+1)→Fin d→R := fun t=>Fin.cases (U t) (F t)
      (∀ x∈E,RealConverges (fun t=>dot (M t x.1) (M t x.2)) (V x)) ∧
      0≤realListSum E V

set_option maxHeartbeats 1000000 in
theorem target_macro_limit_edges_energy {m d n h k : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin (h+1)→CentroidBlock m) (F : Fin n→CentroidBlock m)
    (am : ∀ i,A i∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (r : CentroidBlock m→Fin (n+1)) (ra : ∀ i,r (A i)=0) (rf : ∀ i,r (F i)=i.succ)
    (α : Nat→Fin (h+1)→R) (α0 : ∀ t i,0≤α t i) (α1 : ∀ t,finSum (α t)=1)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    let Z := centroidCodeScaled X T
    let U := fun t=>coordinates (fun j=>Z t (A j)) (α t)
    let G := fun t i=>Z t (F i)
    TargetMacroLimitEdges k U G →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro Z U G data
  obtain ⟨E,ct,dup,ne,v,lim,mass⟩ := data
  let src : Fin (n+1)→Fin (h+1)→CentroidBlock m := Fin.cases A (fun i _=>F i)
  have ret (i : Fin (n+1)) (j : Fin (h+1)) : r (src i j)=i := by
    refine Fin.cases ?_ (fun i=>?_) i
    · exact ra j
    · exact rf i
  have mem (i : Fin (n+1)) (j : Fin (h+1)) : src i j∈centroidBlocks C := by
    refine Fin.cases ?_ (fun i=>?_) i
    · exact am j
    · exact fm i
  let u : Nat→Fin (n+1)→Fin (h+1)→R := fun t=>Fin.cases (α t) (fun _=>fun j=>if j=0 then 1 else 0)
  have u0 t (i : Fin (n+1)) (j : Fin (h+1)) : 0≤u t i j := by
    refine Fin.cases (α0 t j) (fun _=>?_) i
    change 0≤ (if j=0 then (1:R) else 0)
    split <;> grind only
  have sz (i : Fin h) : i.succ ≠ (0 : Fin (h+1)) := by
    intro e
    have J := congrArg (fun j : Fin (h+1)=>j.val) e
    simp at J
  have u1 t (i : Fin (n+1)) : finSum (u t i)=1 := by
    refine Fin.cases (α1 t) (fun _=>?_) i
    change finSum (fun j : Fin (h+1)=>if j=0 then (1:R) else 0)=1
    rw [AwgnFieldProjection.finSum_succ]
    simp only [sz,ite_false,ite_true,AwgnFieldToolkit.add_zero,AwgnFieldProjection.finSum_zero]
  have cmp t (i : Fin (n+1)) :
      coordinates (fun j=>centroidCodeScaled X T t (src i j)) (u t i)=Fin.cases (U t) (G t) i := by
    refine Fin.cases rfl (fun i=>?_) i
    funext l
    change finSum (fun j : Fin (h+1)=>(if j=0 then (1:R) else 0)*G t i l)=G t i l
    rw [AwgnFieldProjection.finSum_succ]
    simp only [sz,ite_false,ite_true,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero,Lean.Grind.Semiring.one_mul,AwgnFieldProjection.finSum_zero]
  have cardAux (k l : Nat) (ct : k*(k-1)≤2*l) : 4*((k:R)*(k:R)-(k:R))≤8*(l:R) := by
    cases k with
    | zero =>
      have H := nat_real_nonnegative l
      change (4:R)*(0*0-0)≤8*(l:R)
      have J := AwgnFieldToolkit.mul_nonneg (show (0:R)≤8 by grind) H
      grind only
    | succ k =>
      have J := nat_real_le ct
      rw [Nat.add_sub_cancel] at J
      rw [natr_mul,natr_mul,natr_add] at J
      have E' : ((k+1:Nat):R)=((k:Nat):R)+1 := by exact natr_add k 1
      rw [E'] 
      have J' := AwgnFieldToolkit.mul_le_mul_of_nonneg_left J (show (0:R)≤4 by grind)
      grind only
  have card := cardAux k E.length ct
  apply selected_weighted_macro_pairs_lower (by omega : 0<h+1) C full reg ho X hX T
    src r ret mem u u0 u1 E dup ne card v mass φ φ0 φ1
  intro x hx
  dsimp only
  simp only [cmp]
  exact lim x hx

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
