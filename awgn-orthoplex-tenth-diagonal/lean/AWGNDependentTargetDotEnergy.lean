import AWGNDependentSelectedMacroEnergy
import AWGNEighthTwoMacroScores

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks)

theorem target_dot_edges_physical_energy_dependent {m d n k : Nat} (ha : Fin n→Nat) (hp : ∀ i,0<ha i)
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (src : (i : Fin n)→Fin (ha i)→CentroidBlock m) (r : CentroidBlock m→Fin n)
    (ret : ∀ i j,r (src i j)=i) (mem : ∀ i j,src i j∈centroidBlocks C)
    (u : Nat→(i : Fin n)→Fin (ha i)→R)
    (u0 : ∀ t i j,0≤u t i j) (u1 : ∀ t i,finSum (u t i)=1)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    let G := fun t i=>coordinates (fun j=>centroidCodeScaled X T t (src i j)) (u t i)
    HasTargetDotEdges k G →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro G data
  obtain ⟨E,ct,dup,ne,v,lim,mass⟩ := data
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
  exact selected_weighted_macro_pairs_lower_dependent ha hp C full reg ho X hX T src r ret mem
    u u0 u1 E dup ne (cardAux k E.length ct) v mass φ φ0 φ1 lim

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
