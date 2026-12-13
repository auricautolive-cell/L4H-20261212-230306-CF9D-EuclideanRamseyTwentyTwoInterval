import RamseyIntervalCore

private def gap29Paths0 : List (RamseyCell 22) := [
  ⟨(43/90), [(7,1), (10,2), (6,1), (12,3), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(2/3), [(10,2), (6,1), (14,4), (5,1), (4,1), (8,2), (2,1)]⟩,
  ⟨(115/114), [(10,2), (12,3), (9,2), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(133/90), [(6,1), (9,2), (5,1), (11,3), (4,1), (3,1), (2,1)]⟩,
  ⟨(113/60), [(17,6), (21,9), (11,3), (8,2), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(107/48), [(15,5), (13,4), (8,2), (4,1), (10,3), (3,1), (2,1), (1,1)]⟩,
  ⟨(289/114), [(5,1), (8,2), (4,1), (10,3), (3,1), (2,1), (1,1)]⟩,
  ⟨(61/21), [(16,6), (20,9), (10,3), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(155/48), [(5,1), (14,5), (12,4), (7,2), (3,1), (9,3), (2,1), (1,1)]⟩,
  ⟨(403/114), [(10,3), (4,1), (7,2), (3,1), (9,3), (2,1), (1,1)]⟩,
  ⟨(167/42), [(10,3), (18,8), (15,6), (19,9), (13,5), (9,3), (6,2), (2,1), (1,1)]⟩,
  ⟨(239/54), [(7,2), (9,3), (3,1), (6,2), (14,6), (8,3), (1,1)]⟩
]
private theorem gap29Paths0_checked :
    ramseyCellCheck 29 (1/2) (17/3) (239/54) (⟨0, by decide⟩ : Fin 22) 0
      gap29Paths0 = true := by decide +kernel

private def gap29Paths1 : List (RamseyCell 22) := [
  ⟨(517/114), [(7,2), (9,3), (3,1), (6,2), (2,1), (8,3), (1,1)]⟩,
  ⟨(121/24), [(11,4), (17,8), (14,6), (18,9), (12,5), (8,3), (5,2), (1,1)]⟩,
  ⟨(97/18), [(14,6), (18,9), (19,10), (20,11), (21,12), (13,6), (7,3)]⟩,
  ⟨(50/9), [(18,9), (19,10), (6,2), (8,3), (2,1), (5,2), (1,1), (7,3)]⟩,
  ⟨(163/27), [(19,10), (20,11), (12,5), (10,4), (16,8), (13,6), (5,2), (11,5), (7,3), (4,2)]⟩,
  ⟨(115/18), [(10,4), (13,6), (17,9), (5,2), (7,3), (1,1), (4,2)]⟩,
  ⟨(59/9), [(8,3), (17,9), (18,10), (19,11), (21,13), (4,2)]⟩,
  ⟨(106/15), [(17,9), (18,10), (19,11), (21,13), (15,8), (12,6), (4,2), (10,5)]⟩,
  ⟨(133/18), [(19,11), (11,5), (5,2), (9,4), (12,6), (16,9), (4,2), (6,3)]⟩,
  ⟨(139/18), [(11,5), (15,8), (7,3), (16,9), (17,10), (4,2), (6,3), (21,14)]⟩,
  ⟨(121/15), [(3,1), (9,4), (16,9), (17,10), (18,11), (20,13), (14,8), (11,6)]⟩,
  ⟨(151/18), [(16,9), (17,10), (18,11), (10,5), (4,2), (8,4), (11,6), (15,9), (3,2)]⟩
]
private theorem gap29Paths1_checked :
    ramseyCellCheck 29 (1/2) (17/3) (151/18) (⟨0, by decide⟩ : Fin 22) (239/54)
      gap29Paths1 = true := by decide +kernel

private def gap29Paths2 : List (RamseyCell 22) := [
  ⟨(685/78), [(7,3), (13,7), (10,5), (14,8), (6,3), (15,9), (16,10), (3,2)]⟩,
  ⟨(167/18), [(5,2), (10,5), (14,8), (8,4), (15,9), (16,10), (17,11), (9,5), (3,2)]⟩,
  ⟨(85/9), [(14,8), (15,9), (11,6), (17,11), (9,5), (3,2)]⟩,
  ⟨(148/15), [(14,8), (15,9), (8,4), (6,3), (12,7), (9,5), (13,8), (3,2)]⟩,
  ⟨(185/18), [(8,4), (2,1), (4,2), (9,5), (13,8), (14,9), (15,10)]⟩,
  ⟨(94/9), [(8,4), (2,1), (4,2), (13,8), (14,9), (10,6), (16,11)]⟩,
  ⟨(463/42), [(12,7), (6,3), (13,8), (14,9), (7,4), (5,3), (11,7), (8,5)]⟩,
  ⟨(205/18), [(13,8), (14,9), (15,10), (7,4), (1,1), (5,3), (8,5), (12,8)]⟩,
  ⟨(505/42), [(4,2), (10,6), (7,4), (11,7), (5,3), (3,2), (12,8), (13,9), (6,4)]⟩,
  ⟨(112/9), [(4,2), (7,4), (11,7), (12,8), (13,9), (14,10), (6,4)]⟩,
  ⟨(547/42), [(11,7), (12,8), (5,3), (3,2), (9,6), (6,4), (10,7), (4,3)]⟩,
  ⟨(40/3), [(12,8), (13,9), (5,3), (3,2), (6,4), (10,7), (11,8)]⟩
]
private theorem gap29Paths2_checked :
    ramseyCellCheck 29 (1/2) (17/3) (40/3) (⟨0, by decide⟩ : Fin 22) (151/18)
      gap29Paths2 = true := by decide +kernel

private def gap29Paths3 : List (RamseyCell 22) := [
  ⟨(407/30), [(14,10), (5,3), (9,6), (1,1), (10,7), (11,8), (4,3)]⟩,
  ⟨(761/54), [(8,5), (5,3), (9,6), (3,2), (10,7), (11,8), (12,9), (14,11)]⟩,
  ⟨(43/3), [(21,18), (9,6), (10,7), (1,1), (12,9), (4,3), (2,2)]⟩,
  ⟨(437/30), [(9,6), (10,7), (11,8), (13,10), (4,3), (8,6)]⟩,
  ⟨(1165/78), [(5,3), (10,7), (3,2), (1,1), (7,5), (4,3), (8,6), (2,2)]⟩,
  ⟨(1189/78), [(18,15), (17,14), (3,2), (1,1), (7,5), (4,3), (8,6), (2,2)]⟩,
  ⟨(647/42), [(16,13), (21,19), (7,5), (20,18), (8,6), (9,7)]⟩,
  ⟨(467/30), [(12,9), (3,2), (7,5), (1,1), (8,6), (9,7), (2,2)]⟩,
  ⟨(1243/78), [(6,4), (3,2), (7,5), (1,1), (4,3), (9,7), (2,2)]⟩,
  ⟨(1267/78), [(6,4), (3,2), (7,5), (8,6), (17,15), (16,14), (2,2)]⟩,
  ⟨(689/42), [(19,17), (7,5), (8,6), (9,7), (15,13), (20,19), (6,5)]⟩,
  ⟨(497/30), [(7,5), (8,6), (9,7), (11,9), (2,2), (6,5)]⟩
]
private theorem gap29Paths3_checked :
    ramseyCellCheck 29 (1/2) (17/3) (497/30) (⟨0, by decide⟩ : Fin 22) (40/3)
      gap29Paths3 = true := by decide +kernel

private def gap29Paths4 : List (RamseyCell 22) := [
  ⟨(1321/78), [(3,2), (8,6), (4,3), (11,9), (5,4), (2,2), (6,5)]⟩,
  ⟨(311/18), [(17,15), (16,14), (15,13), (13,11), (19,18), (5,4), (2,2), (6,5)]⟩,
  ⟨(731/42), [(8,6), (14,12), (19,18), (5,4), (2,2), (17,16)]⟩,
  ⟨(421/24), [(8,6), (10,8), (1,1), (5,4), (2,2), (6,5), (7,6)]⟩,
  ⟨(1399/78), [(8,6), (10,8), (4,3), (1,1), (5,4), (17,16), (6,5), (7,6)]⟩,
  ⟨(1189/66), [(10,8), (4,3), (1,1), (5,4), (6,5), (7,6)]⟩,
  ⟨(773/42), [(10,8), (18,17), (21,21), (17,16), (5,4), (6,5), (7,6), (8,7)]⟩,
  ⟨(1891/102), [(4,3), (1,1), (5,4), (6,5), (7,6), (9,8)]⟩,
  ⟨(1477/78), [(4,3), (16,15), (5,4), (6,5), (7,6), (9,8), (3,3)]⟩,
  ⟨(1255/66), [(4,3), (5,4), (6,5), (7,6), (9,8), (3,3)]⟩,
  ⟨(815/42), [(4,3), (15,14), (14,13), (13,12), (11,10), (17,17), (3,3)]⟩,
  ⟨(1993/102), [(4,3), (5,4), (6,5), (8,7), (20,21), (3,3)]⟩
]
private theorem gap29Paths4_checked :
    ramseyCellCheck 29 (1/2) (17/3) (1993/102) (⟨0, by decide⟩ : Fin 22) (497/30)
      gap29Paths4 = true := by decide +kernel

private def gap29Paths5 : List (RamseyCell 22) := [
  ⟨(59/3), [(14,13), (1,1), (7,6), (20,21), (16,16), (3,3)]⟩,
  ⟨(1321/66), [(5,4), (6,5), (8,7), (2,2), (16,16), (19,20), (15,15), (4,4)]⟩,
  ⟨(857/42), [(13,12), (12,11), (10,9), (16,16), (19,20), (15,15), (3,3), (4,4)]⟩,
  ⟨(2095/102), [(5,4), (7,6), (19,20), (15,15), (18,19), (3,3), (4,4)]⟩,
  ⟨(62/3), [(6,5), (19,20), (15,15), (2,2), (14,14), (13,13)]⟩,
  ⟨(1387/66), [(6,5), (19,20), (21,23), (18,19), (14,14), (3,3), (4,4)]⟩,
  ⟨(899/42), [(9,8), (15,15), (18,19), (14,14), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(2197/102), [(18,19), (14,14), (17,18), (2,2), (3,3), (19,21), (5,5)]⟩,
  ⟨(65/3), [(18,19), (14,14), (1,1), (13,13), (12,12), (16,17), (10,10)]⟩,
  ⟨(1453/66), [(20,22), (17,18), (13,13), (2,2), (3,3), (4,4), (6,6)]⟩,
  ⟨(941/42), [(17,18), (13,13), (1,1), (12,12), (11,11), (10,10), (8,8), (14,15)]⟩,
  ⟨(2299/102), [(21,24), (1,1), (2,2), (3,3), (5,5), (17,19)]⟩
]
private theorem gap29Paths5_checked :
    ramseyCellCheck 29 (1/2) (17/3) (2299/102) (⟨0, by decide⟩ : Fin 22) (1993/102)
      gap29Paths5 = true := by decide +kernel

private def gap29Paths6 : List (RamseyCell 22) := [
  ⟨(68/3), [(12,12), (11,11), (10,10), (4,4), (17,19), (13,14)]⟩,
  ⟨(2887/126), [(12,12), (11,11), (10,10), (9,9), (17,19), (19,22), (13,14)]⟩,
  ⟨(845/36), [(1,1), (10,10), (9,9), (7,7), (13,14), (16,18), (12,13)]⟩,
  ⟨(71/3), [(10,10), (9,9), (7,7), (16,18), (12,13), (15,17)]⟩,
  ⟨(1585/66), [(10,10), (9,9), (8,8), (16,18), (18,21), (15,17), (11,12)]⟩,
  ⟨(737/30), [(9,9), (16,18), (18,21), (12,13), (15,17), (11,12), (17,20), (10,11)]⟩,
  ⟨(151/6), [(8,8), (7,7), (15,17), (21,26), (11,12), (14,16), (10,11), (9,10), (13,15)]⟩,
  ⟨(77/3), [(6,6), (11,12), (14,16), (10,11), (18,22), (9,10), (8,9)]⟩,
  ⟨(2035/78), [(6,6), (14,16), (20,25), (10,11), (13,15), (9,10), (8,9), (7,8)]⟩,
  ⟨(239/9), [(16,19), (10,11), (13,15), (9,10), (15,18), (8,9), (7,8), (11,13)]⟩,
  ⟨(1777/66), [(13,15), (19,24), (9,10), (12,14), (8,9), (7,8), (6,7)]⟩,
  ⟨(1307/48), [(3,3), (17,21), (12,14), (8,9), (14,17), (7,8), (6,7), (5,6)]⟩
]
private theorem gap29Paths6_checked :
    ramseyCellCheck 29 (1/2) (17/3) (1307/48) (⟨0, by decide⟩ : Fin 22) (2299/102)
      gap29Paths6 = true := by decide +kernel

private def gap29Paths7 : List (RamseyCell 22) := [
  ⟨(83/3), [(9,10), (12,14), (8,9), (16,20), (7,8), (6,7), (19,25), (15,19)]⟩,
  ⟨(421/15), [(12,14), (18,23), (8,9), (11,13), (7,8), (6,7), (5,6), (4,5)]⟩,
  ⟨(2563/90), [(8,9), (11,13), (7,8), (13,16), (6,7), (5,6), (4,5), (3,4)]⟩,
  ⟨(86/3), [(11,13), (7,8), (15,19), (6,7), (5,6), (9,11), (3,4)]⟩,
  ⟨29, [(11,13), (13,16), (10,12), (6,7), (5,6), (4,5), (3,4)]⟩
]
private theorem gap29Paths7_checked :
    ramseyCellCheck 29 (1/2) (17/3) 29 (⟨0, by decide⟩ : Fin 22) (1307/48)
      gap29Paths7 = true := by decide +kernel

private def gap29Join0 := gap29Paths0 ++ gap29Paths1
private theorem gap29Join0_checked :
    ramseyCellCheck 29 (1/2) (17/3) (151/18) (⟨0, by decide⟩ : Fin 22) 0
      gap29Join0 = true := ramseyCellCheck_append gap29Paths0_checked gap29Paths1_checked

private def gap29Join1 := gap29Paths2 ++ gap29Paths3
private theorem gap29Join1_checked :
    ramseyCellCheck 29 (1/2) (17/3) (497/30) (⟨0, by decide⟩ : Fin 22) (151/18)
      gap29Join1 = true := ramseyCellCheck_append gap29Paths2_checked gap29Paths3_checked

private def gap29Join2 := gap29Paths4 ++ gap29Paths5
private theorem gap29Join2_checked :
    ramseyCellCheck 29 (1/2) (17/3) (2299/102) (⟨0, by decide⟩ : Fin 22) (497/30)
      gap29Join2 = true := ramseyCellCheck_append gap29Paths4_checked gap29Paths5_checked

private def gap29Join3 := gap29Paths6 ++ gap29Paths7
private theorem gap29Join3_checked :
    ramseyCellCheck 29 (1/2) (17/3) 29 (⟨0, by decide⟩ : Fin 22) (2299/102)
      gap29Join3 = true := ramseyCellCheck_append gap29Paths6_checked gap29Paths7_checked

private def gap29Join4 := gap29Join0 ++ gap29Join1
private theorem gap29Join4_checked :
    ramseyCellCheck 29 (1/2) (17/3) (497/30) (⟨0, by decide⟩ : Fin 22) 0
      gap29Join4 = true := ramseyCellCheck_append gap29Join0_checked gap29Join1_checked

private def gap29Join5 := gap29Join2 ++ gap29Join3
private theorem gap29Join5_checked :
    ramseyCellCheck 29 (1/2) (17/3) 29 (⟨0, by decide⟩ : Fin 22) (497/30)
      gap29Join5 = true := ramseyCellCheck_append gap29Join2_checked gap29Join3_checked

private def gap29Join6 := gap29Join4 ++ gap29Join5
private theorem gap29Join6_checked :
    ramseyCellCheck 29 (1/2) (17/3) 29 (⟨0, by decide⟩ : Fin 22) 0
      gap29Join6 = true := ramseyCellCheck_append gap29Join4_checked gap29Join5_checked

private theorem gap29 : ramseyMaxGap 29 22 (1/2) ≤ (17/3) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl gap29Join6_checked
  have h := ramseyBound_of_numericCover 29 (1/2) (17/3) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

theorem exactGap29 : ramseyMaxGap 29 22 (1/2) = (17/3) := by
  refine le_antisymm gap29 ?_
  apply ramsey22Witness (p := 29) (q := (1/2)) (beta := (71/3))
    (left := (46/3)) (right := 21) <;> try norm_num
  intro k
  fin_cases k
  · exact ⟨0, by norm_num [ramseyLiftValue]⟩
  · exact ⟨1, by norm_num [ramseyLiftValue]⟩
  · exact ⟨2, by norm_num [ramseyLiftValue]⟩
  · exact ⟨3, by norm_num [ramseyLiftValue]⟩
  · exact ⟨4, by norm_num [ramseyLiftValue]⟩
  · exact ⟨5, by norm_num [ramseyLiftValue]⟩
  · exact ⟨6, by norm_num [ramseyLiftValue]⟩
  · exact ⟨7, by norm_num [ramseyLiftValue]⟩
  · exact ⟨8, by norm_num [ramseyLiftValue]⟩
  · exact ⟨9, by norm_num [ramseyLiftValue]⟩
  · exact ⟨10, by norm_num [ramseyLiftValue]⟩
  · exact ⟨12, by norm_num [ramseyLiftValue]⟩
  · exact ⟨13, by norm_num [ramseyLiftValue]⟩
  · exact ⟨14, by norm_num [ramseyLiftValue]⟩
  · exact ⟨15, by norm_num [ramseyLiftValue]⟩
  · exact ⟨17, by norm_num [ramseyLiftValue]⟩
  · exact ⟨18, by norm_num [ramseyLiftValue]⟩
  · exact ⟨19, by norm_num [ramseyLiftValue]⟩
  · exact ⟨21, by norm_num [ramseyLiftValue]⟩
  · exact ⟨22, by norm_num [ramseyLiftValue]⟩
  · exact ⟨24, by norm_num [ramseyLiftValue]⟩
  · exact ⟨25, by norm_num [ramseyLiftValue]⟩

private def ramseyMidpoint0Paths0 : List (RamseyCell 22) := [
  ⟨(2847/6400), [(9,1), (8,1), (7,1), (6,1), (5,1), (3,1)]⟩,
  ⟨(7511/6400), [(8,1), (7,1), (6,1), (5,1), (4,1), (3,1)]⟩,
  ⟨(487/256), [(7,1), (6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(16839/6400), [(7,1), (6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(21503/6400), [(6,1), (5,1), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(26167/6400), [(5,1), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(30831/6400), [(5,1), (11,3), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(69551/12800), [(8,2), (4,1), (10,3), (3,1), (2,1), (1,1)]⟩,
  ⟨(1145/192), [(4,1), (7,2), (3,1), (9,3), (2,1), (1,1)]⟩,
  ⟨(114209/17600), [(10,3), (14,5), (3,1), (9,3), (2,1), (13,5), (1,1)]⟩,
  ⟨(11279/1600), [(7,2), (19,8), (17,7), (13,5), (8,3), (1,1)]⟩,
  ⟨(19507/2560), [(9,3), (13,5), (18,8), (16,7), (12,5), (7,3)]⟩
]
private theorem ramseyMidpoint0Paths0_checked :
    ramseyCellCheck 33 (583/1600) (1203/160) (19507/2560) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint0Paths0 = true := by decide +kernel

private def ramseyMidpoint0Paths1 : List (RamseyCell 22) := [
  ⟨(161839/20800), [(11,4), (21,10), (8,3), (5,2), (1,1), (7,3)]⟩,
  ⟨(106863/12800), [(6,2), (8,3), (12,5), (17,8), (1,1), (4,2)]⟩,
  ⟨(176997/20800), [(3,1), (10,4), (20,10), (7,3), (4,2)]⟩,
  ⟨(116191/12800), [(3,1), (10,4), (5,2), (7,3), (11,5), (16,8)]⟩,
  ⟨(38431/4160), [(17,8), (21,11), (2,1), (9,4), (19,10), (6,3)]⟩,
  ⟨(6297/640), [(3,1), (21,11), (15,7), (13,6), (9,4), (4,2), (6,3)]⟩,
  ⟨(207313/20800), [(3,1), (5,2), (16,8), (20,11), (4,2), (6,3)]⟩,
  ⟨(33817/3200), [(5,2), (9,4), (14,7), (12,6), (8,4), (3,2)]⟩,
  ⟨(51893/4800), [(20,11), (21,12), (12,6), (15,8), (19,11)]⟩,
  ⟨(18279/1600), [(7,3), (2,1), (4,2), (8,4), (13,7), (11,6)]⟩,
  ⟨(38481/3200), [(7,3), (12,6), (10,5), (6,3), (1,1), (3,2)]⟩,
  ⟨(20261/1600), [(2,1), (13,7), (17,10), (11,6), (9,5), (7,4)]⟩
]
private theorem ramseyMidpoint0Paths1_checked :
    ramseyCellCheck 33 (583/1600) (1203/160) (20261/1600) (⟨0, by decide⟩ : Fin 22) (19507/2560)
      ramseyMidpoint0Paths1 = true := by decide +kernel

private def ramseyMidpoint0Paths2 : List (RamseyCell 22) := [
  ⟨(62387/4800), [(13,7), (6,3), (18,11), (19,12), (20,13), (16,10)]⟩,
  ⟨(371543/27200), [(8,4), (18,11), (19,12), (15,9), (12,7), (5,3), (10,6), (17,11)]⟩,
  ⟨(69127/4800), [(4,2), (9,5), (16,10), (17,11), (18,12), (14,9), (8,5)]⟩,
  ⟨(2905/192), [(12,7), (17,11), (13,8), (10,6), (3,2), (8,5), (6,4)]⟩,
  ⟨(76123/4800), [(13,8), (19,13), (14,9), (15,10), (16,11), (12,8), (9,6)]⟩,
  ⟨(90131/5440), [(7,4), (15,10), (11,7), (8,5), (1,1), (6,4), (4,3)]⟩,
  ⟨(221791/12800), [(5,3), (12,8), (13,9), (14,10), (10,7), (7,5)]⟩,
  ⟨(28909/1600), [(8,5), (13,9), (9,6), (6,4), (10,7), (4,3), (2,2)]⟩,
  ⟨(1203/64), [(9,6), (3,2), (10,7), (11,8), (12,9), (8,6), (2,2)]⟩,
  ⟨(31241/1600), [(10,7), (11,8), (7,5), (4,3), (8,6), (2,2)]⟩,
  ⟨(32529/1600), [(3,2), (7,5), (1,1), (8,6), (9,7), (10,8), (6,5)]⟩,
  ⟨(6739/320), [(7,5), (8,6), (9,7), (5,4), (2,2), (6,5)]⟩
]
private theorem ramseyMidpoint0Paths2_checked :
    ramseyCellCheck 33 (583/1600) (1203/160) (6739/320) (⟨0, by decide⟩ : Fin 22) (20261/1600)
      ramseyMidpoint0Paths2 = true := by decide +kernel

private def ramseyMidpoint0Paths3 : List (RamseyCell 22) := [
  ⟨(34861/1600), [(8,6), (4,3), (1,1), (5,4), (12,10), (6,5), (7,6)]⟩,
  ⟨(121811/5440), [(9,7), (10,8), (5,4), (6,5), (7,6), (3,3)]⟩,
  ⟨(478639/20800), [(4,3), (5,4), (6,5), (7,6), (8,7), (3,3)]⟩,
  ⟨(37861/1600), [(4,3), (5,4), (6,5), (7,6), (8,7), (9,8), (11,10)]⟩,
  ⟨(269509/11200), [(5,4), (6,5), (7,6), (2,2), (3,3), (4,4)]⟩,
  ⟨(132371/5440), [(6,5), (7,6), (2,2), (3,3), (4,4)]⟩,
  ⟨(118429/4800), [(6,5), (8,7), (2,2), (3,3), (4,4)]⟩,
  ⟨(681677/27200), [(6,5), (1,1), (2,2), (3,3), (4,4)]⟩,
  ⟨(121927/4800), [(7,6), (1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(701499/27200), [(1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(5017/192), [(1,1), (2,2), (3,3), (4,4), (6,6)]⟩,
  ⟨(721321/27200), [(1,1), (2,2), (3,3), (4,4), (6,6)]⟩
]
private theorem ramseyMidpoint0Paths3_checked :
    ramseyCellCheck 33 (583/1600) (1203/160) (721321/27200) (⟨0, by decide⟩ : Fin 22) (6739/320)
      ramseyMidpoint0Paths3 = true := by decide +kernel

private def ramseyMidpoint0Paths4 : List (RamseyCell 22) := [
  ⟨(128923/4800), [(1,1), (2,2), (3,3), (5,5), (8,8)]⟩,
  ⟨(305509/11200), [(1,1), (2,2), (13,13), (18,19), (17,18), (21,23)]⟩,
  ⟨(310319/11200), [(1,1), (13,13), (18,19), (17,18), (16,17), (20,22)]⟩,
  ⟨(318481/11200), [(13,13), (12,12), (17,18), (16,17), (15,16), (14,15)]⟩,
  ⟨(793943/27200), [(11,11), (16,17), (15,16), (14,15), (13,14), (12,13)]⟩,
  ⟨(910367/30400), [(9,9), (15,16), (14,15), (13,14), (12,13), (11,12), (10,11)]⟩,
  ⟨(344881/11200), [(6,6), (13,14), (12,13), (11,12), (10,11), (9,10), (8,9)]⟩,
  ⟨(50571/1600), [(12,13), (11,12), (10,11), (9,10), (8,9), (6,7)]⟩,
  ⟨(412751/12800), [(11,12), (10,11), (9,10), (8,9), (7,8), (5,6)]⟩,
  ⟨(422079/12800), [(10,11), (9,10), (8,9), (7,8), (6,7), (4,5)]⟩,
  ⟨33, [(9,10), (8,9), (12,14), (6,7), (4,5)]⟩
]
private theorem ramseyMidpoint0Paths4_checked :
    ramseyCellCheck 33 (583/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) (721321/27200)
      ramseyMidpoint0Paths4 = true := by decide +kernel

private def ramseyMidpoint0Join0 := ramseyMidpoint0Paths0 ++ ramseyMidpoint0Paths1
private theorem ramseyMidpoint0Join0_checked :
    ramseyCellCheck 33 (583/1600) (1203/160) (20261/1600) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint0Join0 = true := ramseyCellCheck_append ramseyMidpoint0Paths0_checked ramseyMidpoint0Paths1_checked

private def ramseyMidpoint0Join1 := ramseyMidpoint0Paths2 ++ ramseyMidpoint0Paths3
private theorem ramseyMidpoint0Join1_checked :
    ramseyCellCheck 33 (583/1600) (1203/160) (721321/27200) (⟨0, by decide⟩ : Fin 22) (20261/1600)
      ramseyMidpoint0Join1 = true := ramseyCellCheck_append ramseyMidpoint0Paths2_checked ramseyMidpoint0Paths3_checked

private def ramseyMidpoint0Join2 := ramseyMidpoint0Join0 ++ ramseyMidpoint0Join1
private theorem ramseyMidpoint0Join2_checked :
    ramseyCellCheck 33 (583/1600) (1203/160) (721321/27200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint0Join2 = true := ramseyCellCheck_append ramseyMidpoint0Join0_checked ramseyMidpoint0Join1_checked

private def ramseyMidpoint0Join3 := ramseyMidpoint0Join2 ++ ramseyMidpoint0Paths4
private theorem ramseyMidpoint0Join3_checked :
    ramseyCellCheck 33 (583/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint0Join3 = true := ramseyCellCheck_append ramseyMidpoint0Join2_checked ramseyMidpoint0Paths4_checked

private theorem ramseyMidpoint0 : ramseyMaxGap 33 22 (583/1600) ≤ (1203/160) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint0Join3_checked
  have h := ramseyBound_of_numericCover 33 (583/1600) (1203/160) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

theorem ramseySlab0 :
    ∀ u ∈ Set.Icc ((9/25) : ℝ) (59/160), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (9/25) (59/160)
  convert ramseyMidpoint0 using 1 <;> norm_num

private def ramseyMidpoint1Paths0 : List (RamseyCell 22) := [
  ⟨(15141/30400), [(9,1), (8,1), (7,1), (6,1), (5,1), (3,1)]⟩,
  ⟨(13839/12800), [(8,1), (7,1), (6,1), (5,1), (16,4), (3,1)]⟩,
  ⟨(2211/1280), [(7,1), (6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(11821/4800), [(7,1), (6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(20607/6400), [(6,1), (5,1), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(25383/6400), [(12,3), (5,1), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(30159/6400), [(5,1), (11,3), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(687/128), [(8,2), (15,5), (10,3), (3,1), (2,1), (1,1)]⟩,
  ⟨(76191/12800), [(20,8), (18,7), (14,5), (9,3), (2,1), (1,1)]⟩,
  ⟨(111591/17600), [(7,2), (3,1), (9,3), (2,1), (1,1)]⟩,
  ⟨(10887/1600), [(4,1), (19,8), (17,7), (13,5), (8,3), (1,1)]⟩,
  ⟨(23761/3200), [(17,7), (9,3), (13,5), (18,8), (16,7), (12,5), (7,3)]⟩
]
private theorem ramseyMidpoint1Paths0_checked :
    ramseyCellCheck 33 (597/1600) (1203/160) (23761/3200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint1Paths0 = true := by decide +kernel

private def ramseyMidpoint1Paths1 : List (RamseyCell 22) := [
  ⟨(12081/1600), [(9,3), (18,8), (8,3), (12,5), (7,3)]⟩,
  ⟨(137859/17600), [(6,2), (16,7), (5,2), (1,1), (7,3)]⟩,
  ⟨(172083/20800), [(3,1), (19,9), (10,4), (17,8), (7,3), (4,2)]⟩,
  ⟨(531/64), [(6,2), (8,3), (5,2), (7,3), (4,2)]⟩,
  ⟨(150993/17600), [(6,2), (8,3), (5,2), (15,7), (4,2)]⟩,
  ⟨(37521/4160), [(14,6), (10,4), (5,2), (7,3), (9,4), (16,8), (6,3)]⟩,
  ⟨(14469/1600), [(10,4), (5,2), (7,3), (4,2), (6,3)]⟩,
  ⟨(30123/3200), [(10,4), (15,7), (2,1), (11,5), (4,2), (14,7)]⟩,
  ⟨(203127/20800), [(15,7), (5,2), (9,4), (4,2), (6,3)]⟩,
  ⟨(15663/1600), [(3,1), (5,2), (9,4), (4,2), (6,3)]⟩,
  ⟨(131247/12800), [(3,1), (5,2), (9,4), (14,7), (12,6), (8,4)]⟩,
  ⟨(16857/1600), [(11,5), (14,7), (4,2), (15,8), (19,11)]⟩
]
private theorem ramseyMidpoint1Paths1_checked :
    ramseyCellCheck 33 (597/1600) (1203/160) (16857/1600) (⟨0, by decide⟩ : Fin 22) (23761/3200)
      ramseyMidpoint1Paths1 = true := by decide +kernel

private def ramseyMidpoint1Paths2 : List (RamseyCell 22) := [
  ⟨(35701/3200), [(7,3), (2,1), (4,2), (8,4), (13,7), (3,2)]⟩,
  ⟨(314697/27200), [(5,2), (18,10), (2,1), (10,5), (16,9), (21,13), (3,2)]⟩,
  ⟨(326901/27200), [(12,6), (10,5), (6,3), (1,1), (3,2)]⟩,
  ⟨(40477/3200), [(2,1), (6,3), (11,6), (9,5), (5,3)]⟩,
  ⟨(21447/1600), [(17,10), (18,11), (19,12), (9,5), (12,7), (16,10), (10,6)]⟩,
  ⟨(22641/1600), [(11,6), (15,9), (9,5), (16,10), (17,11), (18,12), (8,5)]⟩,
  ⟨(71999/4800), [(12,7), (17,11), (13,8), (10,6), (14,9), (8,5), (6,4)]⟩,
  ⟨(75581/4800), [(13,8), (20,14), (14,9), (15,10), (16,11), (12,8), (9,6)]⟩,
  ⟨(88941/5440), [(10,6), (15,10), (5,3), (8,5), (1,1), (6,4), (4,3)]⟩,
  ⟨(27407/1600), [(11,7), (5,3), (12,8), (13,9), (14,10), (4,3), (7,5)]⟩,
  ⟨(543141/30400), [(12,8), (13,9), (3,2), (6,4), (10,7), (4,3), (2,2)]⟩,
  ⟨(29763/1600), [(9,6), (3,2), (10,7), (11,8), (12,9), (2,2)]⟩
]
private theorem ramseyMidpoint1Paths2_checked :
    ramseyCellCheck 33 (597/1600) (1203/160) (29763/1600) (⟨0, by decide⟩ : Fin 22) (16857/1600)
      ramseyMidpoint1Paths2 = true := by decide +kernel

private def ramseyMidpoint1Paths3 : List (RamseyCell 22) := [
  ⟨(30957/1600), [(6,4), (11,8), (1,1), (4,3), (8,6), (2,2)]⟩,
  ⟨(32151/1600), [(3,2), (7,5), (1,1), (8,6), (9,7), (10,8)]⟩,
  ⟨(6669/320), [(7,5), (8,6), (9,7), (5,4), (2,2), (6,5)]⟩,
  ⟨(34539/1600), [(8,6), (4,3), (1,1), (5,4), (2,2), (6,5), (7,6)]⟩,
  ⟨(389253/17600), [(9,7), (10,8), (5,4), (6,5), (7,6), (3,3)]⟩,
  ⟨(473361/20800), [(10,8), (11,9), (5,4), (6,5), (7,6), (3,3)]⟩,
  ⟨(36927/1600), [(4,3), (5,4), (6,5), (2,2), (8,7), (3,3)]⟩,
  ⟨(488883/20800), [(5,4), (6,5), (7,6), (8,7), (9,8), (11,10)]⟩,
  ⟨(724227/30400), [(5,4), (1,1), (7,6), (9,8), (3,3), (4,4)]⟩,
  ⟨(131181/5440), [(5,4), (1,1), (7,6), (2,2), (3,3), (4,4)]⟩,
  ⟨(313791/12800), [(6,5), (7,6), (2,2), (3,3), (4,4)]⟩,
  ⟨(676203/27200), [(6,5), (1,1), (2,2), (3,3), (4,4)]⟩
]
private theorem ramseyMidpoint1Paths3_checked :
    ramseyCellCheck 33 (597/1600) (1203/160) (676203/27200) (⟨0, by decide⟩ : Fin 22) (29763/1600)
      ramseyMidpoint1Paths3 = true := by decide +kernel

private def ramseyMidpoint1Paths4 : List (RamseyCell 22) := [
  ⟨(323343/12800), [(6,5), (1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(696501/27200), [(1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(66579/2560), [(1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(716799/27200), [(1,1), (2,2), (3,3), (4,4), (6,6)]⟩,
  ⟨(42897/1600), [(1,1), (2,2), (3,3), (5,5), (8,8)]⟩,
  ⟨(737097/27200), [(1,1), (2,2), (13,13), (11,11), (17,18)]⟩,
  ⟨(88203/3200), [(15,15), (19,20), (13,13), (11,11), (17,18), (16,17), (20,22)]⟩,
  ⟨(116403/4160), [(1,1), (12,12), (17,18), (16,17), (15,16), (19,21)]⟩,
  ⟨(18219/640), [(1,1), (3,3), (16,17), (15,16), (14,15), (18,20)]⟩,
  ⟨(93277/3200), [(11,11), (9,9), (15,16), (14,15), (13,14), (12,13)]⟩,
  ⟨(48033/1600), [(8,8), (14,15), (13,14), (12,13), (16,18), (10,11)]⟩,
  ⟨(49299/1600), [(7,7), (13,14), (12,13), (11,12), (10,11), (9,10), (8,9)]⟩
]
private theorem ramseyMidpoint1Paths4_checked :
    ramseyCellCheck 33 (597/1600) (1203/160) (49299/1600) (⟨0, by decide⟩ : Fin 22) (676203/27200)
      ramseyMidpoint1Paths4 = true := by decide +kernel

private def ramseyMidpoint1Paths5 : List (RamseyCell 22) := [
  ⟨(10047/320), [(12,13), (11,12), (10,11), (9,10), (8,9), (7,8)]⟩,
  ⟨(51429/1600), [(11,12), (10,11), (9,10), (8,9), (7,8), (5,6)]⟩,
  ⟨(52623/1600), [(10,11), (9,10), (8,9), (7,8), (6,7), (4,5)]⟩,
  ⟨33, [(9,10), (8,9), (12,14), (6,7), (4,5)]⟩
]
private theorem ramseyMidpoint1Paths5_checked :
    ramseyCellCheck 33 (597/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) (49299/1600)
      ramseyMidpoint1Paths5 = true := by decide +kernel

private def ramseyMidpoint1Join0 := ramseyMidpoint1Paths0 ++ ramseyMidpoint1Paths1
private theorem ramseyMidpoint1Join0_checked :
    ramseyCellCheck 33 (597/1600) (1203/160) (16857/1600) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint1Join0 = true := ramseyCellCheck_append ramseyMidpoint1Paths0_checked ramseyMidpoint1Paths1_checked

private def ramseyMidpoint1Join1 := ramseyMidpoint1Paths2 ++ ramseyMidpoint1Paths3
private theorem ramseyMidpoint1Join1_checked :
    ramseyCellCheck 33 (597/1600) (1203/160) (676203/27200) (⟨0, by decide⟩ : Fin 22) (16857/1600)
      ramseyMidpoint1Join1 = true := ramseyCellCheck_append ramseyMidpoint1Paths2_checked ramseyMidpoint1Paths3_checked

private def ramseyMidpoint1Join2 := ramseyMidpoint1Paths4 ++ ramseyMidpoint1Paths5
private theorem ramseyMidpoint1Join2_checked :
    ramseyCellCheck 33 (597/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) (676203/27200)
      ramseyMidpoint1Join2 = true := ramseyCellCheck_append ramseyMidpoint1Paths4_checked ramseyMidpoint1Paths5_checked

private def ramseyMidpoint1Join3 := ramseyMidpoint1Join0 ++ ramseyMidpoint1Join1
private theorem ramseyMidpoint1Join3_checked :
    ramseyCellCheck 33 (597/1600) (1203/160) (676203/27200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint1Join3 = true := ramseyCellCheck_append ramseyMidpoint1Join0_checked ramseyMidpoint1Join1_checked

private def ramseyMidpoint1Join4 := ramseyMidpoint1Join3 ++ ramseyMidpoint1Join2
private theorem ramseyMidpoint1Join4_checked :
    ramseyCellCheck 33 (597/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint1Join4 = true := ramseyCellCheck_append ramseyMidpoint1Join3_checked ramseyMidpoint1Join2_checked

private theorem ramseyMidpoint1 : ramseyMaxGap 33 22 (597/1600) ≤ (1203/160) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint1Join4_checked
  have h := ramseyBound_of_numericCover 33 (597/1600) (1203/160) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

theorem ramseySlab1 :
    ∀ u ∈ Set.Icc ((59/160) : ℝ) (151/400), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (59/160) (151/400)
  convert ramseyMidpoint1 using 1 <;> norm_num

private def ramseyMidpoint2Paths0 : List (RamseyCell 22) := [
  ⟨(2573/3200), [(9,1), (8,1), (7,1), (6,1), (5,1), (3,1)]⟩,
  ⟨(5003/3200), [(8,1), (7,1), (6,1), (5,1), (4,1), (2,1)]⟩,
  ⟨(6107/2560), [(7,1), (6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(8051/2560), [(6,1), (5,1), (4,1), (14,4), (11,3), (7,2)]⟩,
  ⟨(1999/512), [(12,3), (5,1), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(11939/2560), [(5,1), (11,3), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(33503/6400), [(19,7), (15,5), (10,3), (3,1), (2,1), (1,1)]⟩,
  ⟨(38363/6400), [(4,1), (7,2), (14,5), (9,3), (2,1), (1,1)]⟩,
  ⟨(6727/1024), [(12,4), (19,8), (3,1), (6,2), (2,1), (1,1)]⟩,
  ⟨(21263/3200), [(7,2), (9,3), (13,5), (8,3), (1,1)]⟩,
  ⟨(49351/7040), [(7,2), (9,3), (6,2), (2,1), (8,3), (1,1)]⟩,
  ⟨(23693/3200), [(15,6), (18,8), (8,3), (12,5), (7,3)]⟩
]
private theorem ramseyMidpoint2Paths0_checked :
    ramseyCellCheck 33 (243/640) (2483/320) (23693/3200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint2Paths0 = true := by decide +kernel

private def ramseyMidpoint2Paths1 : List (RamseyCell 22) := [
  ⟨(54697/7040), [(9,3), (6,2), (8,3), (5,2), (1,1), (7,3)]⟩,
  ⟨(26123/3200), [(6,2), (16,7), (14,6), (17,8), (7,3), (4,2)]⟩,
  ⟨(60043/7040), [(6,2), (8,3), (5,2), (7,3), (4,2)]⟩,
  ⟨(28553/3200), [(14,6), (17,8), (21,11), (15,7), (13,6), (16,8), (6,3)]⟩,
  ⟨(90841/9600), [(10,4), (15,7), (13,6), (11,5), (4,2), (6,3)]⟩,
  ⟨(30983/3200), [(15,7), (5,2), (9,4), (4,2), (6,3)]⟩,
  ⟨(98131/9600), [(3,1), (5,2), (9,4), (14,7), (12,6), (8,4)]⟩,
  ⟨(33413/3200), [(11,5), (14,7), (4,2), (6,3), (19,11)]⟩,
  ⟨(49541/4480), [(9,4), (2,1), (4,2), (8,4), (13,7), (3,2)]⟩,
  ⟨(58643/5120), [(7,3), (12,6), (10,5), (16,9), (21,13), (3,2)]⟩,
  ⟨(25883/2176), [(12,6), (10,5), (6,3), (1,1), (3,2)]⟩,
  ⟨(30443/2432), [(2,1), (6,3), (11,6), (9,5), (7,4)]⟩
]
private theorem ramseyMidpoint2Paths1_checked :
    ramseyCellCheck 33 (243/640) (2483/320) (30443/2432) (⟨0, by decide⟩ : Fin 22) (23693/3200)
      ramseyMidpoint2Paths1 = true := by decide +kernel

private def ramseyMidpoint2Paths2 : List (RamseyCell 22) := [
  ⟨(42383/3200), [(17,10), (18,11), (19,12), (9,5), (12,7), (16,10), (10,6)]⟩,
  ⟨(44813/3200), [(11,6), (15,9), (9,5), (16,10), (17,11), (18,12), (8,5)]⟩,
  ⟨(47243/3200), [(4,2), (16,10), (17,11), (7,4), (10,6), (14,9), (8,5), (6,4)]⟩,
  ⟨(90133/5760), [(2,1), (13,8), (20,14), (14,9), (15,10), (16,11), (12,8), (9,6)]⟩,
  ⟨(94507/5760), [(7,4), (15,10), (11,7), (8,5), (1,1), (6,4), (4,3)]⟩,
  ⟨(98881/5760), [(5,3), (12,8), (13,9), (14,10), (10,7), (7,5)]⟩,
  ⟨(20651/1152), [(5,3), (13,9), (9,6), (6,4), (10,7), (4,3), (2,2)]⟩,
  ⟨(107629/5760), [(9,6), (16,12), (10,7), (11,8), (12,9), (8,6), (2,2)]⟩,
  ⟨(112003/5760), [(10,7), (11,8), (7,5), (4,3), (8,6), (2,2)]⟩,
  ⟨(13061/640), [(3,2), (12,9), (14,11), (8,6), (9,7), (10,8), (6,5)]⟩,
  ⟨(108659/5120), [(7,5), (8,6), (9,7), (10,8), (11,9), (20,18), (16,14)]⟩,
  ⟨(267049/12160), [(8,6), (9,7), (10,8), (5,4), (6,5), (7,6)]⟩
]
private theorem ramseyMidpoint2Paths2_checked :
    ramseyCellCheck 33 (243/640) (2483/320) (267049/12160) (⟨0, by decide⟩ : Fin 22) (30443/2432)
      ramseyMidpoint2Paths2 = true := by decide +kernel

private def ramseyMidpoint2Paths3 : List (RamseyCell 22) := [
  ⟨(2891/128), [(4,3), (5,4), (6,5), (7,6), (8,7)]⟩,
  ⟨(55787/2432), [(4,3), (5,4), (6,5), (2,2), (8,7), (3,3)]⟩,
  ⟨(14941/640), [(4,3), (5,4), (6,5), (7,6), (8,7), (3,3)]⟩,
  ⟨(288169/12160), [(5,4), (1,1), (7,6), (2,2), (3,3), (4,4)]⟩,
  ⟨(260731/10880), [(5,4), (1,1), (7,6), (2,2), (3,3), (4,4)]⟩,
  ⟨(124787/5120), [(6,5), (7,6), (2,2), (3,3), (4,4)]⟩,
  ⟨(268993/10880), [(6,5), (1,1), (2,2), (3,3), (4,4)]⟩,
  ⟨(25735/1024), [(6,5), (1,1), (2,2), (3,3), (4,4)]⟩,
  ⟨(55451/2176), [(1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(132563/5120), [(1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(285517/10880), [(1,1), (2,2), (3,3), (4,4), (6,6)]⟩,
  ⟨(170783/6400), [(1,1), (2,2), (3,3), (4,4), (7,7)]⟩
]
private theorem ramseyMidpoint2Paths3_checked :
    ramseyCellCheck 33 (243/640) (2483/320) (170783/6400) (⟨0, by decide⟩ : Fin 22) (267049/12160)
      ramseyMidpoint2Paths3 = true := by decide +kernel

private def ramseyMidpoint2Paths4 : List (RamseyCell 22) := [
  ⟨(293779/10880), [(1,1), (2,2), (13,13), (11,11), (17,18)]⟩,
  ⟨(175643/6400), [(1,1), (2,2), (18,19), (17,18), (16,17), (20,22)]⟩,
  ⟨(17857/640), [(1,1), (12,12), (17,18), (16,17), (15,16), (19,21)]⟩,
  ⟨(91591/3200), [(12,12), (11,11), (16,17), (15,16), (14,15), (13,14)]⟩,
  ⟨(15007/512), [(10,10), (15,16), (14,15), (13,14), (12,13), (11,12)]⟩,
  ⟨(287461/9600), [(1,1), (14,15), (13,14), (12,13), (11,12), (10,11)]⟩,
  ⟨(294751/9600), [(7,7), (13,14), (12,13), (11,12), (10,11), (9,10), (8,9)]⟩,
  ⟨(302041/9600), [(12,13), (11,12), (10,11), (9,10), (8,9), (6,7)]⟩,
  ⟨(309331/9600), [(11,12), (10,11), (9,10), (8,9), (7,8), (5,6)]⟩,
  ⟨33, [(10,11), (9,10), (8,9), (7,8), (6,7), (4,5)]⟩
]
private theorem ramseyMidpoint2Paths4_checked :
    ramseyCellCheck 33 (243/640) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) (170783/6400)
      ramseyMidpoint2Paths4 = true := by decide +kernel

private def ramseyMidpoint2Join0 := ramseyMidpoint2Paths0 ++ ramseyMidpoint2Paths1
private theorem ramseyMidpoint2Join0_checked :
    ramseyCellCheck 33 (243/640) (2483/320) (30443/2432) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint2Join0 = true := ramseyCellCheck_append ramseyMidpoint2Paths0_checked ramseyMidpoint2Paths1_checked

private def ramseyMidpoint2Join1 := ramseyMidpoint2Paths2 ++ ramseyMidpoint2Paths3
private theorem ramseyMidpoint2Join1_checked :
    ramseyCellCheck 33 (243/640) (2483/320) (170783/6400) (⟨0, by decide⟩ : Fin 22) (30443/2432)
      ramseyMidpoint2Join1 = true := ramseyCellCheck_append ramseyMidpoint2Paths2_checked ramseyMidpoint2Paths3_checked

private def ramseyMidpoint2Join2 := ramseyMidpoint2Join0 ++ ramseyMidpoint2Join1
private theorem ramseyMidpoint2Join2_checked :
    ramseyCellCheck 33 (243/640) (2483/320) (170783/6400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint2Join2 = true := ramseyCellCheck_append ramseyMidpoint2Join0_checked ramseyMidpoint2Join1_checked

private def ramseyMidpoint2Join3 := ramseyMidpoint2Join2 ++ ramseyMidpoint2Paths4
private theorem ramseyMidpoint2Join3_checked :
    ramseyCellCheck 33 (243/640) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint2Join3 = true := ramseyCellCheck_append ramseyMidpoint2Join2_checked ramseyMidpoint2Paths4_checked

private theorem ramseyMidpoint2 : ramseyMaxGap 33 22 (243/640) ≤ (2483/320) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint2Join3_checked
  have h := ramseyBound_of_numericCover 33 (243/640) (2483/320) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

theorem ramseySlab2 :
    ∀ u ∈ Set.Icc ((151/400) : ℝ) (611/1600), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (151/400) (611/1600)
  convert ramseyMidpoint2 using 1 <;> norm_num
