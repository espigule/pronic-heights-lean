import Gaps.Height1Data

/-!
# The new patterns at height one

The computation is divided into parts; each theorem uses some of the earlier ones. The digits are listed in
reversed order.
-/

set_option Elab.async false

namespace Pronic.Gaps.Height1

theorem land_1 : Num.Land num (pats.map List.reverse) 10
    1446244239833091247987765883107046342269982694404513551771238 178 1 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0] :=
  Num.land_of_landT (exc := []) (f := 72)
    (by decide +kernel) (by simp)

theorem land_2 : Num.Land num (pats.map List.reverse) 10
    1446244239833091247987765883107046342269982694404513551771238 178 1 [1, 0, 0, 1, 0, 0, 1, 0, 0, 1,
    0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1,
    0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0,
    0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :=
  Num.land_of_landT (exc := []) (f := 58)
    (by decide +kernel) (by simp)

theorem land_3 : Num.Land num (pats.map List.reverse) 10
    1446244239833091247987765883107046342269982694404513551771238 178 1 [1, 0, 0, 1, 0, 0, 0, 1, 0, 0,
    0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1,
    0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :=
  Num.land_of_landT (exc := []) (f := 43)
    (by decide +kernel) (by simp)

theorem land_4 : Num.Land num (pats.map List.reverse) 10
    1446244239833091247987765883107046342269982694404513551771238 178 1 [0, 0, 0, 1, 0, 0, 1, 0, 0, 0,
    1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0] :=
  Num.land_of_landT (exc := [[1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0,
    0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0,
    1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1,
    0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0,
    0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0]]) (f := 72)
    (by decide +kernel) (List.forall_mem_cons.2 ⟨land_2, List.forall_mem_cons.2 ⟨land_3, List.forall_mem_nil _⟩⟩)

theorem land_5 : Num.Land num (pats.map List.reverse) 10
    1446244239833091247987765883107046342269982694404513551771238 178 1 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    :=
  Num.land_of_landT (exc := []) (f := 87)
    (by decide +kernel) (by simp)

theorem land_6 : Num.Land num (pats.map List.reverse) 10
    1446244239833091247987765883107046342269982694404513551771238 178 1 [0, 0, 0, 0, 0, 0, 0, 0, 0] :=
  Num.land_of_landT (exc := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0,
    0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0]]) (f := 55)
    (by decide +kernel) (List.forall_mem_cons.2 ⟨land_1, List.forall_mem_cons.2 ⟨land_4, List.forall_mem_cons.2 ⟨land_5,
      List.forall_mem_nil _⟩⟩⟩)

theorem land_7 : Num.Land num (pats.map List.reverse) 10
    1446244239833091247987765883107046342269982694404513551771238 178 1 [0, 0, 0, 0, 0, 0] :=
  Num.land_of_landT (exc := [[0, 0, 0, 0, 0, 0, 0, 0, 0]]) (f := 47)
    (by decide +kernel) (List.forall_mem_cons.2 ⟨land_6, List.forall_mem_nil _⟩)

theorem land_8 : Num.Land num (pats.map List.reverse) 10
    1446244239833091247987765883107046342269982694404513551771238 178 1 [1, 0, 0, 1, 0, 0, 1, 0, 0, 0,
    1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0,
    0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0] :=
  Num.land_of_landT (exc := []) (f := 63)
    (by decide +kernel) (by simp)

theorem land_9 : Num.Land num (pats.map List.reverse) 10
    1446244239833091247987765883107046342269982694404513551771238 178 1 [0, 0, 0, 1, 0, 0, 1, 0, 0, 1,
    0, 0, 1, 0, 0, 1, 0, 0, 0, 0] :=
  Num.land_of_landT (exc := []) (f := 81)
    (by decide +kernel) (by simp)

theorem land_10 : Num.Land num (pats.map List.reverse) 10
    1446244239833091247987765883107046342269982694404513551771238 178 1 [1, 0, 0, 0, 0] :=
  Num.land_of_landT (exc := [[1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1,
    0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0,
    0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0,
    0, 0, 0]]) (f := 73)
    (by decide +kernel) (List.forall_mem_cons.2 ⟨land_8, List.forall_mem_cons.2 ⟨land_9, List.forall_mem_nil _⟩⟩)

theorem land_11 : Num.Land num (pats.map List.reverse) 10
    1446244239833091247987765883107046342269982694404513551771238 178 1 [0, 0, 0, 0] :=
  Num.land_of_landT (exc := [[0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0]]) (f := 54)
    (by decide +kernel) (List.forall_mem_cons.2 ⟨land_7, List.forall_mem_cons.2 ⟨land_10, List.forall_mem_nil _⟩⟩)

theorem land_ok : Num.LandPats num pats (pats.map List.reverse) 10 1446244239833091247987765883107046342269982694404513551771238 178 :=
  List.forall_mem_cons.2 ⟨⟨1, _, rfl, land_11⟩, List.forall_mem_nil _⟩

end Pronic.Gaps.Height1
