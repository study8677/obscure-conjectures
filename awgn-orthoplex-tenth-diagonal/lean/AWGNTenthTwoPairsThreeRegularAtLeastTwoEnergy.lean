import AWGNTenthTwoPairsThreeRegularFullSupportEnergy
import AWGNTenthTwoPairsThreeRegularLastUnusedEnergy
import AWGNThreeRegularSupportCensus

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent IndexedRank OriginData orthogBlocks)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 13500000 in
theorem actual_two_pairs_three_regular_at_least_two_active_energy {m n f : Nat}
    {V : Fin m→Fin (n+5)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+5)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (s : Nat→R) (K : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+5)→R)
    (Lab : TwoPairsThreeRegularLabels (centroidBlocks C) ω v)
    (F : Fin f→CentroidBlock m) (y : Fin f→Fin (n+5)→R)
    (mass : ∀ B∈centroidBlocks C,ω B+coordSize (v B)=1)
    (fg : ∀ i,F i∈centroidBlocks C) (fi : Function.Injective F)
    (fa : ∀ i j k,F i≠Lab.A j k) (df : ∀ a i,Lab.D a≠F i)
    (P : TwoPairsThreeRegularDivergentPacket (centroidBlocks C) ω v Lab F y (centroidCodeScaled X T) s K)
    (r : Fin 2) (wz : (P.pk r).weight=0) (other : 0<(P.pk (other_polar_label r)).weight)
    (c : Fin 3→R) (c0 : ∀ i,0≤c i)
    (two : ∃ a b,a≠b ∧ 0<c a ∧ 0<c b)
    (aRep : (P.pk r).val=(fun j=> -(coordinates (fun a=>v (Lab.D a)) c j)))
    (sep : ∀ a b,c a=0→0<c b→dot (v (Lab.D a)) (v (Lab.D b))=0)
    (perp : ∀ i,i≠r→∀ a,0<c a→dot (v (Lab.D a)) (P.pk i).val=0)
    (perpF : ∀ i a,0<c a→dot (v (Lab.D a)) (y i)=0)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((2+f:Nat):R))*(((2+f:Nat):R))-((2+f:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t)) := by
  by_cases all : ∀ a,0<c a
  · exact actual_two_pairs_three_regular_full_support_energy C full reg ho X hX T s K K0 sp sL
      ω v Lab F y mass fg fi fa df P r wz c all aRep (fun i ni a=>perp i ni a (all a))
      (fun i a=>perpF i a (all a)) φ φ0 φ1
  · obtain ⟨a,b,ab,ap,bp⟩ := two
    have ex : ∃ j,c j=0 := by
      by_cases h : ∃ j,c j=0
      · exact h
      · exfalso
        apply all
        intro j
        have p := c0 j
        have z : c j≠0 := fun q=>h ⟨j,q⟩
        grind only
    obtain ⟨d,dz⟩ := ex
    have ad : a≠d := fun h=>by rw [h,dz] at ap;grind only
    have bd : b≠d := fun h=>by rw [h,dz] at bp;grind only
    let pick : Fin 2→Fin 3 := Fin.cases a (fun _ : Fin 1=>b)
    have small : ∀ i : Fin 2,i=0∨i=1 := by decide
    have pi : Function.Injective pick := by
      intro i j e
      rcases small i with rfl|rfl <;> rcases small j with rfl|rfl
      · rfl
      · exact False.elim (ab e)
      · exact False.elim (ab e.symm)
      · rfl
    have act i : 0<c (pick i) := Fin.cases (motive:=fun i=>0<c (pick i)) ap (fun _=>bp) i
    have absent i : pick i≠d := Fin.cases (motive:=fun i=>pick i≠d) ad (fun _=>bd) i
    have cover j : j=d∨∃ i,pick i=j := by
      by_cases u : j=a
      · exact Or.inr ⟨0,u.symm⟩
      by_cases e : j=b
      · exact Or.inr ⟨1,e.symm⟩
      left
      apply Fin.ext
      have J:=j.isLt
      have A:=a.isLt
      have B:=b.isLt
      have D:=d.isLt
      have u' : j.val≠a.val := fun h=>u (Fin.ext h)
      have e' : j.val≠b.val := fun h=>e (Fin.ext h)
      have ab' : a.val≠b.val := fun h=>ab (Fin.ext h)
      have ad' : a.val≠d.val := fun h=>ad (Fin.ext h)
      have bd' : b.val≠d.val := fun h=>bd (Fin.ext h)
      omega
    have sep' j (h : ∀ i,pick i≠j) i : dot (v (Lab.D j)) (v (Lab.D (pick i)))=0 := by
      rcases cover j with e|⟨l,hl⟩
      · rw [e];exact sep d _ dz (act i)
      · exact False.elim (h l hl)
    have rep : coordinates (fun i=>v (Lab.D i)) c=
        coordinates (fun i=>v (Lab.D (pick i))) (fun i=>c (pick i)) := by
      funext j
      unfold coordinates
      rw [fin3_finsum_of_three_distinct _ a b d ab ad bd,
        AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
      change c a*v (Lab.D a) j+c b*v (Lab.D b) j+c d*v (Lab.D d) j=
        c a*v (Lab.D a) j+(c b*v (Lab.D b) j+0)
      rw [dz]
      grind only
    exact actual_two_pairs_three_regular_last_unused_energy C full reg ho X hX T s K K0 sp sL
      ω v Lab F y mass fg fi fa df P r wz other pick pi sep' (fun i=>c (pick i)) act d absent cover
      (fun i=>perp _ (other_polar_label_ne _) _ (act i)) (fun i j=>perpF j _ (act i))
      (by simpa only [rep] using aRep) φ φ0 φ1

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
