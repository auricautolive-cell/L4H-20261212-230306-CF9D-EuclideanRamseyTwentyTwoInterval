import RamseyIntervalCore

private def ramseyMidpoint27Paths0 : List (RamseyCell 22) := [
  ⟨(8591/12800), [(7,1), (14,4), (6,1), (9,2), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(28289/20800), [(6,1), (15,5), (5,1), (4,1), (3,1), (7,2)]⟩,
  ⟨(24639/12800), [(9,2), (13,4), (5,1), (8,2), (4,1), (3,1), (2,1)]⟩,
  ⟨(54367/20800), [(16,6), (21,10), (14,5), (4,1), (3,1), (2,1), (6,2)]⟩,
  ⟨(40687/12800), [(14,5), (12,4), (4,1), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(16089/4160), [(10,3), (19,9), (20,10), (13,5), (3,1), (2,1), (1,1)]⟩,
  ⟨(13883/3200), [(4,1), (11,4), (3,1), (2,1), (1,1)]⟩,
  ⟨(7899/1600), [(7,2), (17,8), (14,6), (3,1), (6,2), (2,1), (5,2)]⟩,
  ⟨(72783/12800), [(4,1), (19,10), (21,12), (12,5), (10,4), (2,1), (5,2), (1,1)]⟩,
  ⟨(16627/2560), [(12,5), (16,8), (17,9), (18,10), (14,7), (7,3), (1,1)]⟩,
  ⟨(78479/11200), [(17,9), (18,10), (20,12), (11,5), (9,4), (1,1), (4,2)]⟩,
  ⟨(99183/12800), [(3,1), (11,5), (15,8), (16,9), (17,10), (13,7), (6,3)]⟩
]
private theorem ramseyMidpoint27Paths0_checked :
    ramseyCellCheck 33 (1003/1600) (1203/160) (99183/12800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint27Paths0 = true := by decide +kernel

private def ramseyMidpoint27Paths1 : List (RamseyCell 22) := [
  ⟨(92521/11200), [(15,8), (16,9), (17,10), (19,12), (10,5), (8,4)]⟩,
  ⟨(115231/12800), [(3,1), (5,2), (2,1), (10,5), (14,8), (15,9), (16,10)]⟩,
  ⟨(15431/1600), [(7,3), (13,7), (14,8), (15,9), (11,6), (17,11), (12,7), (9,5)]⟩,
  ⟨(3367/320), [(10,5), (15,9), (17,11), (2,1), (6,3), (12,7), (9,5), (13,8), (3,2)]⟩,
  ⟨(35521/3200), [(11,6), (8,4), (6,3), (9,5), (1,1), (3,2)]⟩,
  ⟨(18841/1600), [(8,4), (12,7), (13,8), (14,9), (16,11), (1,1), (3,2), (11,7)]⟩,
  ⟨(79519/6400), [(2,1), (16,11), (10,6), (7,4), (5,3), (8,5)]⟩,
  ⟨(63113/4800), [(4,2), (10,6), (11,7), (12,8), (13,9), (14,10), (9,6)]⟩,
  ⟨(30661/2240), [(4,2), (7,4), (12,8), (5,3), (15,11), (9,6), (6,4)]⟩,
  ⟨(23001/1600), [(7,4), (12,8), (13,9), (8,5), (3,2), (9,6), (10,7), (11,8)]⟩,
  ⟨(167347/11200), [(14,10), (8,5), (5,3), (9,6), (6,4), (11,8), (4,3)]⟩,
  ⟨(25007/1600), [(8,5), (9,6), (10,7), (11,8), (12,9), (4,3)]⟩
]
private theorem ramseyMidpoint27Paths1_checked :
    ramseyCellCheck 33 (1003/1600) (1203/160) (25007/1600) (⟨0, by decide⟩ : Fin 22) (99183/12800)
      ramseyMidpoint27Paths1 = true := by decide +kernel

private def ramseyMidpoint27Paths2 : List (RamseyCell 22) := [
  ⟨(181389/11200), [(5,3), (10,7), (3,2), (13,10), (7,5), (4,3), (8,6)]⟩,
  ⟨(509433/30400), [(10,7), (11,8), (6,4), (1,1), (7,5), (8,6), (2,2)]⟩,
  ⟨(195431/11200), [(12,9), (6,4), (3,2), (7,5), (4,3), (9,7), (2,2)]⟩,
  ⟨(547547/30400), [(6,4), (7,5), (8,6), (9,7), (10,8), (5,4)]⟩,
  ⟨(207111/11200), [(3,2), (8,6), (10,8), (5,4), (2,2)]⟩,
  ⟨(246191/12800), [(16,14), (15,13), (14,12), (12,10), (18,17), (21,21), (17,16), (6,5)]⟩,
  ⟨(222837/11200), [(8,6), (10,8), (4,3), (1,1), (5,4), (6,5), (7,6)]⟩,
  ⟨(262239/12800), [(10,8), (17,16), (20,20), (4,3), (5,4), (6,5), (7,6), (8,7)]⟩,
  ⟨(237557/11200), [(4,3), (5,4), (6,5), (7,6), (9,8), (3,3)]⟩,
  ⟨(278287/12800), [(4,3), (5,4), (6,5), (11,10), (16,16), (19,20), (3,3)]⟩,
  ⟨(250921/11200), [(4,3), (5,4), (11,10), (16,16), (21,23), (15,15), (18,19), (3,3)]⟩,
  ⟨(476767/20800), [(5,4), (7,6), (15,15), (2,2), (3,3), (4,4)]⟩
]
private theorem ramseyMidpoint27Paths2_checked :
    ramseyCellCheck 33 (1003/1600) (1203/160) (476767/20800) (⟨0, by decide⟩ : Fin 22) (25007/1600)
      ramseyMidpoint27Paths2 = true := by decide +kernel

private def ramseyMidpoint27Paths3 : List (RamseyCell 22) := [
  ⟨(265641/11200), [(10,9), (15,15), (20,22), (14,14), (17,18), (2,2), (3,3), (4,4)]⟩,
  ⟨(4691/192), [(14,14), (17,18), (19,21), (13,13), (12,12), (11,11), (15,16), (5,5)]⟩,
  ⟨(758747/30400), [(13,13), (16,17), (1,1), (2,2), (3,3), (4,4), (6,6)]⟩,
  ⟨(123293/4800), [(1,1), (2,2), (3,3), (8,8), (13,14), (16,18), (18,21)]⟩,
  ⟨(42077/1600), [(11,11), (10,10), (9,9), (7,7), (18,21), (12,13), (15,17)]⟩,
  ⟨(129311/4800), [(1,1), (2,2), (7,7), (12,13), (15,17), (17,20), (14,16)]⟩,
  ⟨(88321/3200), [(9,9), (8,8), (15,17), (17,20), (11,12), (14,16), (10,11), (18,22)]⟩,
  ⟨(3657/128), [(7,7), (5,5), (14,16), (16,19), (10,11), (9,10), (8,9)]⟩,
  ⟨(93083/3200), [(14,16), (18,22), (21,27), (13,15), (9,10), (12,14), (7,8)]⟩,
  ⟨(47641/1600), [(5,5), (10,11), (15,18), (9,10), (8,9), (14,17), (11,13)]⟩,
  ⟨(339111/11200), [(17,21), (20,26), (12,14), (8,9), (7,8), (6,7)]⟩,
  ⟨(49647/1600), [(3,3), (12,14), (14,17), (8,9), (7,8), (6,7), (5,6)]⟩
]
private theorem ramseyMidpoint27Paths3_checked :
    ramseyCellCheck 33 (1003/1600) (1203/160) (49647/1600) (⟨0, by decide⟩ : Fin 22) (476767/20800)
      ramseyMidpoint27Paths3 = true := by decide +kernel

private def ramseyMidpoint27Paths4 : List (RamseyCell 22) := [
  ⟨(353153/11200), [(16,20), (19,25), (11,13), (7,8), (6,7), (5,6), (4,5)]⟩,
  ⟨(567607/17600), [(11,13), (13,16), (7,8), (6,7), (5,6), (4,5)]⟩,
  ⟨(73439/2240), [(15,19), (18,24), (10,12), (6,7), (5,6), (4,5), (3,4)]⟩,
  ⟨33, [(10,12), (6,7), (5,6), (4,5), (8,10)]⟩
]
private theorem ramseyMidpoint27Paths4_checked :
    ramseyCellCheck 33 (1003/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) (49647/1600)
      ramseyMidpoint27Paths4 = true := by decide +kernel

private def ramseyMidpoint27Join0 := ramseyMidpoint27Paths0 ++ ramseyMidpoint27Paths1
private theorem ramseyMidpoint27Join0_checked :
    ramseyCellCheck 33 (1003/1600) (1203/160) (25007/1600) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint27Join0 = true := ramseyCellCheck_append ramseyMidpoint27Paths0_checked ramseyMidpoint27Paths1_checked

private def ramseyMidpoint27Join1 := ramseyMidpoint27Paths2 ++ ramseyMidpoint27Paths3
private theorem ramseyMidpoint27Join1_checked :
    ramseyCellCheck 33 (1003/1600) (1203/160) (49647/1600) (⟨0, by decide⟩ : Fin 22) (25007/1600)
      ramseyMidpoint27Join1 = true := ramseyCellCheck_append ramseyMidpoint27Paths2_checked ramseyMidpoint27Paths3_checked

private def ramseyMidpoint27Join2 := ramseyMidpoint27Join0 ++ ramseyMidpoint27Join1
private theorem ramseyMidpoint27Join2_checked :
    ramseyCellCheck 33 (1003/1600) (1203/160) (49647/1600) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint27Join2 = true := ramseyCellCheck_append ramseyMidpoint27Join0_checked ramseyMidpoint27Join1_checked

private def ramseyMidpoint27Join3 := ramseyMidpoint27Join2 ++ ramseyMidpoint27Paths4
private theorem ramseyMidpoint27Join3_checked :
    ramseyCellCheck 33 (1003/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint27Join3 = true := ramseyCellCheck_append ramseyMidpoint27Join2_checked ramseyMidpoint27Paths4_checked

private theorem ramseyMidpoint27 : ramseyMaxGap 33 22 (1003/1600) ≤ (1203/160) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint27Join3_checked
  have h := ramseyBound_of_numericCover 33 (1003/1600) (1203/160) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

theorem ramseySlab27 :
    ∀ u ∈ Set.Icc ((249/400) : ℝ) (101/160), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (249/400) (101/160)
  convert ramseyMidpoint27 using 1 <;> norm_num

private def ramseyMidpoint28Paths0 : List (RamseyCell 22) := [
  ⟨(13101/22400), [(7,1), (14,4), (6,1), (5,1), (4,1), (3,1)]⟩,
  ⟨(1667/1280), [(6,1), (9,2), (5,1), (4,1), (3,1), (7,2)]⟩,
  ⟨(109309/54400), [(6,1), (11,3), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(16443/6400), [(5,1), (8,2), (4,1), (3,1), (2,1)]⟩,
  ⟨(178227/54400), [(8,2), (10,3), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(98431/25600), [(19,9), (20,10), (4,1), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(118799/25600), [(4,1), (9,3), (3,1), (6,2), (2,1), (1,1)]⟩,
  ⟨(3439/640), [(9,3), (19,10), (21,12), (6,2), (8,3), (2,1), (1,1)]⟩,
  ⟨(398123/67200), [(4,1), (15,7), (12,5), (16,8), (13,6), (5,2), (1,1)]⟩,
  ⟨(21249/3200), [(16,8), (17,9), (18,10), (20,12), (5,2), (7,3), (1,1)]⟩,
  ⟨(208183/28800), [(3,1), (14,7), (11,5), (15,8), (12,6), (4,2)]⟩,
  ⟨(25303/3200), [(14,7), (15,8), (16,9), (17,10), (19,12), (1,1), (6,3)]⟩
]
private theorem ramseyMidpoint28Paths0_checked :
    ramseyCellCheck 33 (2027/3200) (2483/320) (25303/3200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint28Paths0 = true := by decide +kernel

private def ramseyMidpoint28Paths1 : List (RamseyCell 22) := [
  ⟨(244669/28800), [(3,1), (9,4), (19,12), (13,7), (10,5), (14,8), (11,6)]⟩,
  ⟨(29357/3200), [(5,2), (13,7), (14,8), (15,9), (16,10), (18,12)]⟩,
  ⟨(56231/5760), [(7,3), (10,5), (15,9), (8,4), (18,12), (12,7), (9,5)]⟩,
  ⟨(33411/3200), [(10,5), (16,10), (11,6), (4,2), (12,7), (13,8), (3,2)]⟩,
  ⟨(317641/28800), [(11,6), (8,4), (12,7), (9,5), (1,1), (3,2)]⟩,
  ⟨(114157/9600), [(12,7), (13,8), (20,15), (16,11), (7,4), (5,3), (11,7), (8,5)]⟩,
  ⟨(771483/60800), [(6,3), (4,2), (10,6), (7,4), (11,7), (12,8), (20,16), (19,15)]⟩,
  ⟨(43219/3200), [(4,2), (10,6), (11,7), (12,8), (8,5), (15,11), (9,6), (6,4)]⟩,
  ⟨(362431/25600), [(11,7), (12,8), (13,9), (8,5), (3,2), (9,6), (10,7)]⟩,
  ⟨(332083/22400), [(14,10), (8,5), (5,3), (9,6), (6,4), (11,8), (4,3)]⟩,
  ⟨(394863/25600), [(8,5), (9,6), (3,2), (6,4), (12,9), (7,5)]⟩,
  ⟨(360461/22400), [(5,3), (10,7), (11,8), (13,10), (7,5), (4,3), (8,6)]⟩
]
private theorem ramseyMidpoint28Paths1_checked :
    ramseyCellCheck 33 (2027/3200) (2483/320) (360461/22400) (⟨0, by decide⟩ : Fin 22) (25303/3200)
      ramseyMidpoint28Paths1 = true := by decide +kernel

private def ramseyMidpoint28Paths2 : List (RamseyCell 22) := [
  ⟨(85459/5120), [(5,3), (11,8), (6,4), (1,1), (7,5), (8,6), (2,2)]⟩,
  ⟨(388839/22400), [(12,9), (6,4), (3,2), (7,5), (4,3), (9,7), (2,2)]⟩,
  ⟨(1088283/60800), [(6,4), (7,5), (1,1), (4,3), (10,8), (2,2)]⟩,
  ⟨(83007/4480), [(3,2), (8,6), (9,7), (11,9), (5,4), (2,2)]⟩,
  ⟨(488399/25600), [(16,14), (15,13), (13,11), (18,17), (21,21), (5,4), (2,2)]⟩,
  ⟨(443413/22400), [(3,2), (10,8), (4,3), (1,1), (5,4), (6,5), (7,6)]⟩,
  ⟨(520831/25600), [(3,2), (17,16), (20,20), (16,15), (15,14), (14,13), (8,7)]⟩,
  ⟨(27011/1280), [(4,3), (5,4), (6,5), (7,6), (9,8), (3,3)]⟩,
  ⟨(553263/25600), [(4,3), (5,4), (6,5), (10,9), (19,20), (3,3)]⟩,
  ⟨(500169/22400), [(4,3), (5,4), (11,10), (19,20), (21,23), (15,15), (14,14)]⟩,
  ⟨(117139/5120), [(12,11), (10,9), (15,15), (18,19), (2,2), (3,3), (4,4)]⟩,
  ⟨(75651/3200), [(8,7), (20,22), (14,14), (13,13), (3,3), (4,4)]⟩
]
private theorem ramseyMidpoint28Paths2_checked :
    ramseyCellCheck 33 (2027/3200) (2483/320) (75651/3200) (⟨0, by decide⟩ : Fin 22) (360461/22400)
      ramseyMidpoint28Paths2 = true := by decide +kernel

private def ramseyMidpoint28Paths3 : List (RamseyCell 22) := [
  ⟨(140317/5760), [(14,14), (17,18), (19,21), (13,13), (12,12), (11,11), (15,16), (5,5)]⟩,
  ⟨(1510683/60800), [(13,13), (12,12), (2,2), (3,3), (4,4), (6,6)]⟩,
  ⟨(738071/28800), [(1,1), (2,2), (3,3), (8,8), (13,14), (16,18), (18,21)]⟩,
  ⟨(504223/19200), [(1,1), (2,2), (4,4), (18,21), (12,13), (15,17), (21,26)]⟩,
  ⟨(605769/22400), [(1,1), (2,2), (4,4), (15,17), (17,20), (11,12), (14,16)]⟩,
  ⟨(264547/9600), [(8,8), (7,7), (17,20), (11,12), (14,16), (10,11), (9,10)]⟩,
  ⟨(109031/3840), [(1,1), (6,6), (11,12), (16,19), (10,11), (9,10), (15,18)]⟩,
  ⟨(1214153/41600), [(6,6), (4,4), (10,11), (13,15), (9,10), (8,9), (7,8)]⟩,
  ⟨(288871/9600), [(5,5), (10,11), (15,18), (9,10), (12,14), (8,9), (7,8), (6,7)]⟩,
  ⟨(296461/9600), [(4,4), (9,10), (14,17), (8,9), (7,8), (6,7), (5,6)]⟩,
  ⟨(703457/22400), [(16,20), (19,25), (11,13), (7,8), (6,7), (5,6), (4,5)]⟩,
  ⟨(1128823/35200), [(8,9), (13,16), (7,8), (6,7), (5,6), (4,5)]⟩
]
private theorem ramseyMidpoint28Paths3_checked :
    ramseyCellCheck 33 (2027/3200) (2483/320) (1128823/35200) (⟨0, by decide⟩ : Fin 22) (75651/3200)
      ramseyMidpoint28Paths3 = true := by decide +kernel

private def ramseyMidpoint28Paths4 : List (RamseyCell 22) := [
  ⟨(146367/4480), [(15,19), (18,24), (10,12), (6,7), (5,6), (4,5), (3,4)]⟩,
  ⟨33, [(10,12), (6,7), (5,6), (4,5), (8,10)]⟩
]
private theorem ramseyMidpoint28Paths4_checked :
    ramseyCellCheck 33 (2027/3200) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) (1128823/35200)
      ramseyMidpoint28Paths4 = true := by decide +kernel

private def ramseyMidpoint28Join0 := ramseyMidpoint28Paths0 ++ ramseyMidpoint28Paths1
private theorem ramseyMidpoint28Join0_checked :
    ramseyCellCheck 33 (2027/3200) (2483/320) (360461/22400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint28Join0 = true := ramseyCellCheck_append ramseyMidpoint28Paths0_checked ramseyMidpoint28Paths1_checked

private def ramseyMidpoint28Join1 := ramseyMidpoint28Paths2 ++ ramseyMidpoint28Paths3
private theorem ramseyMidpoint28Join1_checked :
    ramseyCellCheck 33 (2027/3200) (2483/320) (1128823/35200) (⟨0, by decide⟩ : Fin 22) (360461/22400)
      ramseyMidpoint28Join1 = true := ramseyCellCheck_append ramseyMidpoint28Paths2_checked ramseyMidpoint28Paths3_checked

private def ramseyMidpoint28Join2 := ramseyMidpoint28Join0 ++ ramseyMidpoint28Join1
private theorem ramseyMidpoint28Join2_checked :
    ramseyCellCheck 33 (2027/3200) (2483/320) (1128823/35200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint28Join2 = true := ramseyCellCheck_append ramseyMidpoint28Join0_checked ramseyMidpoint28Join1_checked

private def ramseyMidpoint28Join3 := ramseyMidpoint28Join2 ++ ramseyMidpoint28Paths4
private theorem ramseyMidpoint28Join3_checked :
    ramseyCellCheck 33 (2027/3200) (2483/320) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint28Join3 = true := ramseyCellCheck_append ramseyMidpoint28Join2_checked ramseyMidpoint28Paths4_checked

private theorem ramseyMidpoint28 : ramseyMaxGap 33 22 (2027/3200) ≤ (2483/320) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint28Join3_checked
  have h := ramseyBound_of_numericCover 33 (2027/3200) (2483/320) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

theorem ramseySlab28 :
    ∀ u ∈ Set.Icc ((101/160) : ℝ) (1017/1600), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (101/160) (1017/1600)
  convert ramseyMidpoint28 using 1 <;> norm_num

private def ramseyMidpoint29Paths0 : List (RamseyCell 22) := [
  ⟨(2061/2560), [(12,3), (6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(9513/6400), [(6,1), (11,3), (5,1), (4,1), (10,3), (2,1)]⟩,
  ⟨(19363/8960), [(13,4), (16,6), (8,2), (4,1), (3,1), (2,1)]⟩,
  ⟨(24357/8960), [(5,1), (10,3), (4,1), (3,1), (9,3), (6,2)]⟩,
  ⟨(30773/8960), [(12,4), (15,6), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(86111/21760), [(20,10), (21,11), (4,1), (9,3), (3,1), (2,1), (8,3)]⟩,
  ⟨(48563/10240), [(13,5), (17,8), (14,6), (6,2), (2,1), (1,1)]⟩,
  ⟨(33963/6400), [(14,6), (20,11), (15,7), (8,3), (2,1), (1,1)]⟩,
  ⟨(23597/3840), [(4,1), (15,7), (12,5), (16,8), (13,6), (2,1), (5,2), (1,1)]⟩,
  ⟨(69683/10240), [(10,4), (18,10), (21,13), (11,5), (9,4), (1,1)]⟩,
  ⟨(67913/8960), [(8,3), (14,7), (15,8), (16,9), (17,10), (1,1), (4,2)]⟩,
  ⟨(73013/8960), [(15,8), (16,9), (18,11), (13,7), (1,1), (8,4)]⟩
]
private theorem ramseyMidpoint29Paths0_checked :
    ramseyCellCheck 33 (163/256) (5043/640) (73013/8960) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint29Paths0 = true := by decide +kernel

private def ramseyMidpoint29Paths1 : List (RamseyCell 22) := [
  ⟨(58413/6400), [(9,4), (7,3), (13,7), (14,8), (15,9), (16,10), (18,12)]⟩,
  ⟨(50403/5120), [(13,7), (10,5), (2,1), (4,2), (1,1), (12,7), (9,5), (3,2)]⟩,
  ⟨(13541/1280), [(21,15), (17,11), (8,4), (6,3), (12,7), (13,8), (7,4)]⟩,
  ⟨(74713/6400), [(8,4), (12,7), (13,8), (14,9), (16,11), (1,1), (3,2)]⟩,
  ⟨(15691/1280), [(6,3), (16,11), (10,6), (7,4), (11,7), (8,5)]⟩,
  ⟨(318501/24320), [(4,2), (10,6), (11,7), (5,3), (8,5), (14,10), (9,6)]⟩,
  ⟨(124963/8960), [(4,2), (11,7), (12,8), (8,5), (3,2), (9,6), (6,4)]⟩,
  ⟨(37261/2560), [(2,1), (13,9), (8,5), (5,3), (9,6), (10,7), (11,8)]⟩,
  ⟨(136373/8960), [(8,5), (9,6), (10,7), (11,8), (7,5)]⟩,
  ⟨(20177/1280), [(8,5), (9,6), (10,7), (12,9), (7,5), (4,3)]⟩,
  ⟨(232671/14080), [(9,6), (10,7), (6,4), (1,1), (7,5), (4,3), (2,2)]⟩,
  ⟨(21807/1280), [(11,8), (6,4), (3,2), (7,5), (8,6), (9,7)]⟩
]
private theorem ramseyMidpoint29Paths1_checked :
    ramseyCellCheck 33 (163/256) (5043/640) (21807/1280) (⟨0, by decide⟩ : Fin 22) (73013/8960)
      ramseyMidpoint29Paths1 = true := by decide +kernel

private def ramseyMidpoint29Paths2 : List (RamseyCell 22) := [
  ⟨(250601/14080), [(6,4), (7,5), (8,6), (9,7), (5,4)]⟩,
  ⟨(165157/8960), [(3,2), (16,14), (15,13), (12,10), (5,4), (2,2)]⟩,
  ⟨(194563/10240), [(7,5), (8,6), (4,3), (18,17), (21,21), (5,4), (2,2)]⟩,
  ⟨(176913/8960), [(3,2), (10,8), (4,3), (1,1), (5,4), (6,5), (7,6)]⟩,
  ⟨(207603/10240), [(11,9), (20,20), (16,15), (15,14), (14,13), (8,7)]⟩,
  ⟨(269263/12800), [(4,3), (5,4), (6,5), (2,2), (9,8), (3,3)]⟩,
  ⟨(220643/10240), [(4,3), (5,4), (6,5), (10,9), (19,20), (3,3)]⟩,
  ⟨(199733/8960), [(4,3), (13,12), (12,11), (10,9), (21,23), (15,15), (14,14)]⟩,
  ⟨(233683/10240), [(5,4), (9,8), (18,19), (2,2), (3,3), (4,4)]⟩,
  ⟨(151043/6400), [(9,8), (20,22), (14,14), (13,13), (3,3), (4,4)]⟩,
  ⟨(93581/3840), [(14,14), (17,18), (19,21), (1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(159367/6400), [(13,13), (12,12), (15,16), (3,3), (4,4), (6,6)]⟩
]
private theorem ramseyMidpoint29Paths2_checked :
    ramseyCellCheck 33 (163/256) (5043/640) (159367/6400) (⟨0, by decide⟩ : Fin 22) (21807/1280)
      ramseyMidpoint29Paths2 = true := by decide +kernel

private def ramseyMidpoint29Paths3 : List (RamseyCell 22) := [
  ⟨(327803/12800), [(1,1), (2,2), (3,3), (8,8), (13,14), (18,21)]⟩,
  ⟨(100621/3840), [(1,1), (2,2), (8,8), (18,21), (12,13), (15,17), (21,26)]⟩,
  ⟨(241973/8960), [(1,1), (13,14), (7,7), (12,13), (17,20), (11,12), (14,16)]⟩,
  ⟨(353743/12800), [(1,1), (15,17), (5,5), (11,12), (14,16), (10,11), (13,15)]⟩,
  ⟨(36811/1280), [(7,7), (6,6), (11,12), (16,19), (10,11), (9,10), (8,9)]⟩,
  ⟨(189017/6400), [(5,5), (10,11), (15,18), (9,10), (8,9), (7,8)]⟩,
  ⟨(116087/3840), [(17,21), (20,26), (9,10), (12,14), (8,9), (7,8), (6,7)]⟩,
  ⟨(199593/6400), [(9,10), (14,17), (8,9), (7,8), (6,7), (5,6)]⟩,
  ⟨(450251/14080), [(2,2), (11,13), (13,16), (7,8), (6,7), (5,6), (4,5)]⟩,
  ⟨(125867/3840), [(13,16), (18,24), (7,8), (10,12), (6,7), (5,6), (4,5), (3,4)]⟩,
  ⟨33, [(10,12), (6,7), (5,6), (4,5), (8,10)]⟩
]
private theorem ramseyMidpoint29Paths3_checked :
    ramseyCellCheck 33 (163/256) (5043/640) 33 (⟨0, by decide⟩ : Fin 22) (159367/6400)
      ramseyMidpoint29Paths3 = true := by decide +kernel

private def ramseyMidpoint29Join0 := ramseyMidpoint29Paths0 ++ ramseyMidpoint29Paths1
private theorem ramseyMidpoint29Join0_checked :
    ramseyCellCheck 33 (163/256) (5043/640) (21807/1280) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint29Join0 = true := ramseyCellCheck_append ramseyMidpoint29Paths0_checked ramseyMidpoint29Paths1_checked

private def ramseyMidpoint29Join1 := ramseyMidpoint29Paths2 ++ ramseyMidpoint29Paths3
private theorem ramseyMidpoint29Join1_checked :
    ramseyCellCheck 33 (163/256) (5043/640) 33 (⟨0, by decide⟩ : Fin 22) (21807/1280)
      ramseyMidpoint29Join1 = true := ramseyCellCheck_append ramseyMidpoint29Paths2_checked ramseyMidpoint29Paths3_checked

private def ramseyMidpoint29Join2 := ramseyMidpoint29Join0 ++ ramseyMidpoint29Join1
private theorem ramseyMidpoint29Join2_checked :
    ramseyCellCheck 33 (163/256) (5043/640) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint29Join2 = true := ramseyCellCheck_append ramseyMidpoint29Join0_checked ramseyMidpoint29Join1_checked

private theorem ramseyMidpoint29 : ramseyMaxGap 33 22 (163/256) ≤ (5043/640) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint29Join2_checked
  have h := ramseyBound_of_numericCover 33 (163/256) (5043/640) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

theorem ramseySlab29 :
    ∀ u ∈ Set.Icc ((1017/1600) : ℝ) (2041/3200), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (1017/1600) (2041/3200)
  convert ramseyMidpoint29 using 1 <;> norm_num

private def ramseyMidpoint30Paths0 : List (RamseyCell 22) := [
  ⟨(11687/15360), [(12,3), (6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(18473/12800), [(6,1), (11,3), (5,1), (4,1), (10,3), (2,1)]⟩,
  ⟨(191663/89600), [(13,4), (16,6), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(722219/268800), [(5,1), (10,3), (4,1), (3,1), (2,1)]⟩,
  ⟨(306057/89600), [(12,4), (15,6), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(170591/43520), [(20,10), (21,11), (4,1), (9,3), (3,1), (2,1), (8,3)]⟩,
  ⟨(483327/102400), [(13,5), (17,8), (14,6), (3,1), (2,1), (1,1)]⟩,
  ⟨(67499/12800), [(14,6), (20,11), (15,7), (8,3), (2,1), (1,1)]⟩,
  ⟨(706979/115200), [(4,1), (15,7), (16,8), (17,9), (18,10), (11,5), (1,1)]⟩,
  ⟨(694527/102400), [(10,4), (17,9), (19,11), (14,7), (2,1), (9,4), (1,1)]⟩,
  ⟨(675693/89600), [(8,3), (14,7), (15,8), (16,9), (17,10), (13,7)]⟩,
  ⟨(728457/89600), [(15,8), (16,9), (18,11), (13,7), (1,1), (8,4)]⟩
]
private theorem ramseyMidpoint30Paths0_checked :
    ramseyCellCheck 33 (8171/12800) (10163/1280) (728457/89600) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint30Paths0 = true := by decide +kernel

private def ramseyMidpoint30Paths1 : List (RamseyCell 22) := [
  ⟨(4661/512), [(9,4), (7,3), (13,7), (14,8), (15,9), (16,10), (18,12)]⟩,
  ⟨(503407/51200), [(13,7), (10,5), (2,1), (4,2), (1,1), (12,7), (9,5), (3,2)]⟩,
  ⟨(977317/89600), [(15,9), (17,11), (11,6), (8,4), (6,3), (12,7), (13,8), (14,9), (10,6)]⟩,
  ⟨(149209/12800), [(8,4), (12,7), (13,8), (14,9), (16,11), (1,1), (3,2)]⟩,
  ⟨(469477/38400), [(6,3), (16,11), (10,6), (11,7), (8,5)]⟩,
  ⟨(165551/12800), [(2,1), (10,6), (11,7), (12,8), (19,15), (15,11)]⟩,
  ⟨(518503/38400), [(21,17), (20,16), (19,15), (5,3), (15,11), (9,6), (6,4)]⟩,
  ⟨(1438783/102400), [(7,4), (13,9), (5,3), (1,1), (9,6), (10,7)]⟩,
  ⟨(1320499/89600), [(13,9), (14,10), (8,5), (5,3), (9,6), (6,4), (11,8), (4,3)]⟩,
  ⟨(1569519/102400), [(8,5), (5,3), (3,2), (6,4), (12,9), (7,5)]⟩,
  ⟨(1434893/89600), [(5,3), (10,7), (11,8), (13,10), (7,5), (4,3), (8,6)]⟩,
  ⟨(340051/20480), [(5,3), (11,8), (6,4), (1,1), (7,5), (4,3), (2,2)]⟩
]
private theorem ramseyMidpoint30Paths1_checked :
    ramseyCellCheck 33 (8171/12800) (10163/1280) (340051/20480) (⟨0, by decide⟩ : Fin 22) (728457/89600)
      ramseyMidpoint30Paths1 = true := by decide +kernel

private def ramseyMidpoint30Paths2 : List (RamseyCell 22) := [
  ⟨(1549287/89600), [(12,9), (6,4), (3,2), (7,5), (4,3), (9,7), (2,2)]⟩,
  ⟨(1830991/102400), [(6,4), (3,2), (1,1), (4,3), (10,8), (5,4)]⟩,
  ⟨(66099/3584), [(3,2), (8,6), (9,7), (11,9), (5,4), (2,2)]⟩,
  ⟨(1941647/102400), [(7,5), (8,6), (12,10), (21,21), (5,4), (2,2)]⟩,
  ⟨(1766869/89600), [(3,2), (10,8), (4,3), (1,1), (5,4), (6,5), (7,6)]⟩,
  ⟨(2072383/102400), [(11,9), (20,20), (16,15), (15,14), (14,13), (8,7)]⟩,
  ⟨(537679/25600), [(4,3), (5,4), (6,5), (2,2), (9,8), (3,3)]⟩,
  ⟨(2203119/102400), [(4,3), (5,4), (6,5), (10,9), (19,20), (3,3)]⟩,
  ⟨(1702747/76800), [(4,3), (13,12), (12,11), (10,9), (21,23), (15,15), (3,3)]⟩,
  ⟨(174161/7680), [(12,11), (10,9), (15,15), (2,2), (3,3)]⟩,
  ⟨(1800799/76800), [(10,9), (18,19), (20,22), (14,14), (2,2), (3,3), (4,4)]⟩,
  ⟨(919831/38400), [(9,8), (14,14), (1,1), (2,2), (3,3), (4,4)]⟩
]
private theorem ramseyMidpoint30Paths2_checked :
    ramseyCellCheck 33 (8171/12800) (10163/1280) (919831/38400) (⟨0, by decide⟩ : Fin 22) (340051/20480)
      ramseyMidpoint30Paths2 = true := by decide +kernel

private def ramseyMidpoint30Paths3 : List (RamseyCell 22) := [
  ⟨(2206857/89600), [(21,24), (13,13), (1,1), (2,2), (3,3), (5,5)]⟩,
  ⟨(4201963/166400), [(1,1), (11,11), (10,10), (8,8), (13,14)]⟩,
  ⟨(1996903/76800), [(1,1), (10,10), (9,9), (13,14), (18,21), (12,13)]⟩,
  ⟨(3094301/115200), [(1,1), (2,2), (7,7), (12,13), (15,17), (17,20), (11,12), (14,16)]⟩,
  ⟨(1054051/38400), [(1,1), (7,7), (17,20), (11,12), (10,11), (18,22)]⟩,
  ⟨(3241379/115200), [(1,1), (6,6), (11,12), (16,19), (10,11), (9,10)]⟩,
  ⟨(2208103/76800), [(20,25), (18,22), (21,27), (10,11), (9,10), (8,9)]⟩,
  ⟨(226511/7680), [(5,5), (10,11), (15,18), (9,10), (8,9), (7,8)]⟩,
  ⟨(3479033/115200), [(17,21), (20,26), (9,10), (12,14), (8,9), (7,8), (6,7)]⟩,
  ⟨(1201129/38400), [(9,10), (14,17), (8,9), (7,8), (6,7), (5,6)]⟩,
  ⟨(4496119/140800), [(8,9), (13,16), (7,8), (6,7), (5,6), (4,5)]⟩,
  ⟨(3773189/115200), [(13,16), (18,24), (7,8), (10,12), (6,7), (5,6), (4,5), (3,4)]⟩
]
private theorem ramseyMidpoint30Paths3_checked :
    ramseyCellCheck 33 (8171/12800) (10163/1280) (3773189/115200) (⟨0, by decide⟩ : Fin 22) (919831/38400)
      ramseyMidpoint30Paths3 = true := by decide +kernel

private def ramseyMidpoint30Paths4 : List (RamseyCell 22) := [
  ⟨33, [(10,12), (6,7), (5,6), (4,5), (8,10)]⟩
]
private theorem ramseyMidpoint30Paths4_checked :
    ramseyCellCheck 33 (8171/12800) (10163/1280) 33 (⟨0, by decide⟩ : Fin 22) (3773189/115200)
      ramseyMidpoint30Paths4 = true := by decide +kernel

private def ramseyMidpoint30Join0 := ramseyMidpoint30Paths0 ++ ramseyMidpoint30Paths1
private theorem ramseyMidpoint30Join0_checked :
    ramseyCellCheck 33 (8171/12800) (10163/1280) (340051/20480) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint30Join0 = true := ramseyCellCheck_append ramseyMidpoint30Paths0_checked ramseyMidpoint30Paths1_checked

private def ramseyMidpoint30Join1 := ramseyMidpoint30Paths2 ++ ramseyMidpoint30Paths3
private theorem ramseyMidpoint30Join1_checked :
    ramseyCellCheck 33 (8171/12800) (10163/1280) (3773189/115200) (⟨0, by decide⟩ : Fin 22) (340051/20480)
      ramseyMidpoint30Join1 = true := ramseyCellCheck_append ramseyMidpoint30Paths2_checked ramseyMidpoint30Paths3_checked

private def ramseyMidpoint30Join2 := ramseyMidpoint30Join0 ++ ramseyMidpoint30Join1
private theorem ramseyMidpoint30Join2_checked :
    ramseyCellCheck 33 (8171/12800) (10163/1280) (3773189/115200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint30Join2 = true := ramseyCellCheck_append ramseyMidpoint30Join0_checked ramseyMidpoint30Join1_checked

private def ramseyMidpoint30Join3 := ramseyMidpoint30Join2 ++ ramseyMidpoint30Paths4
private theorem ramseyMidpoint30Join3_checked :
    ramseyCellCheck 33 (8171/12800) (10163/1280) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint30Join3 = true := ramseyCellCheck_append ramseyMidpoint30Join2_checked ramseyMidpoint30Paths4_checked

private theorem ramseyMidpoint30 : ramseyMaxGap 33 22 (8171/12800) ≤ (10163/1280) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint30Join3_checked
  have h := ramseyBound_of_numericCover 33 (8171/12800) (10163/1280) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

theorem ramseySlab30 :
    ∀ u ∈ Set.Icc ((2041/3200) : ℝ) (4089/6400), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (2041/3200) (4089/6400)
  convert ramseyMidpoint30 using 1 <;> norm_num
