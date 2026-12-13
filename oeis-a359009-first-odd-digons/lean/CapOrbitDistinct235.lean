import CapFrontierSignatures

namespace A359009.CapOrbitDistinct235
open Lean.Grind Std A401089 RationalCauchy ComplexPair
open CapArrangementIso CapPhaseIso CapFrontierSignatures OrbitCountRecovery

abbrev Pt := ComplexPair Completion

def chordSize (k : Chord) : Nat := min (k.2-k.1) (235-(k.2-k.1))

theorem sizes_checked :
    orbitList.all (fun p=>decide (chordSize p.1=2∧chordSize p.2=113))=true := by decide +kernel

theorem sizes_member (w : ChordPair) (W : w∈orbitList) :
    chordSize w.1=2∧chordSize w.2=113 :=
  _root_.of_decide_eq_true (List.all_eq_true.mp sizes_checked w W)

theorem distinct_digons :
    ∃ P : Int→Completion×Completion,
      ∃ S : Fin 470→(Pt→Prop), Function.Injective S ∧ ∀ i,LiteralFace (PointList P) (S i) := by
  classical
  obtain ⟨P,T⟩ := realize_label_table235
  have H (i : Fin 470) : (i:Nat)<orbitList.length := by rw [orbitList_length]; exact i.isLt
  let w (i : Fin 470) : ChordPair := orbitList[(i:Nat)]'(H i)
  have mem (i : Fin 470) : w i∈orbitList := List.getElem_mem (H i)
  let S (i : Fin 470) : Pt→Prop := Classical.choose (T (w i) (mem i))
  have F (i : Fin 470) : LiteralFace (PointList P) (S i)∧
      ∀ k,FrontierLabel (PointList P) (S i) k↔k=(w i).1∨k=(w i).2 :=
    Classical.choose_spec (T (w i) (mem i))
  refine ⟨P,S,?_,fun i=>(F i).1⟩
  intro i j E
  have A := sizes_member (w i) (mem i)
  have B := sizes_member (w j) (mem j)
  have L : FrontierLabel (PointList P) (S i) (w i).1 := ((F i).2 _).mpr (Or.inl rfl)
  have M : FrontierLabel (PointList P) (S i) (w i).2 := ((F i).2 _).mpr (Or.inr rfl)
  rw [E] at L M
  have L' : (w i).1=(w j).1 := by
    rcases ((F j).2 _).mp L with Q|Q
    · exact Q
    · have R := congrArg chordSize Q
      omega
  have M' : (w i).2=(w j).2 := by
    rcases ((F j).2 _).mp M with Q|Q
    · have R := congrArg chordSize Q
      omega
    · exact Q
  have W : w i=w j := Prod.ext L' M'
  apply Fin.ext
  exact List.Nodup.eq_of_getElem_eq orbitList_nodup (H i) (H j) W

end A359009.CapOrbitDistinct235
