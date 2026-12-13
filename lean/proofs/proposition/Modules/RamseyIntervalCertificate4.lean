import RamseyIntervalCore

private def ramseyMidpoint15Paths0 : List (RamseyCell 22) := [
  ⟨(7763/10400), [(8,1), (11,2), (7,1), (6,1), (5,1), (4,1), (3,1)]⟩,
  ⟨(24807/15200), [(7,1), (10,2), (6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(39209/15200), [(6,1), (9,2), (5,1), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(18343/5600), [(9,2), (5,1), (11,3), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(8171/2080), [(11,3), (8,2), (4,1), (10,3), (3,1), (2,1), (1,1)]⟩,
  ⟨(6919/1600), [(8,2), (4,1), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(50709/10400), [(8,2), (16,6), (10,3), (7,2), (3,1), (9,3), (2,1), (1,1)]⟩,
  ⟨(5791/1120), [(10,3), (7,2), (3,1), (9,3), (2,1), (1,1)]⟩,
  ⟨(80899/13600), [(7,2), (21,10), (15,6), (9,3), (6,2), (2,1), (8,3), (1,1)]⟩,
  ⟨(102491/16800), [(4,1), (9,3), (6,2), (2,1), (8,3), (1,1)]⟩,
  ⟨(70417/10400), [(13,5), (16,7), (20,10), (14,6), (8,3), (5,2), (1,1), (7,3)]⟩,
  ⟨(39567/5600), [(20,10), (21,11), (8,3), (5,2), (1,1), (7,3)]⟩
]
private theorem ramseyMidpoint15Paths0_checked :
    ramseyCellCheck 33 (379/800) (563/80) (39567/5600) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint15Paths0 = true := by decide +kernel

private def ramseyMidpoint15Paths1 : List (RamseyCell 22) := [
  ⟨(80271/10400), [(6,2), (12,5), (15,7), (19,10), (13,6), (7,3), (4,2)]⟩,
  ⟨(44873/5600), [(3,1), (19,10), (20,11), (7,3), (4,2)]⟩,
  ⟨(1383/160), [(19,10), (20,11), (13,6), (11,5), (14,7), (18,10), (12,6)]⟩,
  ⟨(28327/3200), [(13,6), (5,2), (7,3), (18,10), (4,2), (6,3)]⟩,
  ⟨(66887/7200), [(13,6), (17,9), (11,5), (18,10), (19,11), (4,2), (6,3)]⟩,
  ⟨(11071/1120), [(11,5), (18,10), (19,11), (15,8), (21,13), (16,9), (13,7), (17,10), (3,2)]⟩,
  ⟨(8431/800), [(9,4), (12,6), (16,9), (10,5), (17,10), (18,11), (11,6), (3,2)]⟩,
  ⟨(9189/800), [(5,2), (16,9), (17,10), (18,11), (19,12), (21,14), (15,9), (9,5), (3,2)]⟩,
  ⟨(9947/800), [(19,12), (20,13), (14,8), (11,6), (15,9), (16,10), (9,5), (7,4), (5,3), (10,6)]⟩,
  ⟨(2141/160), [(11,6), (16,10), (17,11), (19,13), (13,8), (10,6), (14,9), (15,10), (8,5)]⟩,
  ⟨(11463/800), [(9,5), (13,8), (14,9), (15,10), (16,11), (18,13), (12,8), (6,4)]⟩,
  ⟨(12221/800), [(2,1), (15,10), (17,12), (11,7), (8,5), (12,8), (13,9), (6,4), (4,3)]⟩
]
private theorem ramseyMidpoint15Paths1_checked :
    ramseyCellCheck 33 (379/800) (563/80) (12221/800) (⟨0, by decide⟩ : Fin 22) (39567/5600)
      ramseyMidpoint15Paths1 = true := by decide +kernel

private def ramseyMidpoint15Paths2 : List (RamseyCell 22) := [
  ⟨(12979/800), [(11,7), (12,8), (13,9), (14,10), (16,12), (10,7), (4,3)]⟩,
  ⟨(108783/6400), [(13,9), (15,11), (9,6), (6,4), (10,7), (11,8), (4,3), (2,2)]⟩,
  ⟨(41971/2400), [(9,6), (10,7), (11,8), (7,5), (13,10), (8,6)]⟩,
  ⟨(2899/160), [(9,6), (10,7), (3,2), (1,1), (4,3), (8,6), (2,2)]⟩,
  ⟨(8849/480), [(6,4), (12,9), (7,5), (4,3), (8,6), (2,2)]⟩,
  ⟨(166791/8800), [(3,2), (7,5), (1,1), (8,6), (9,7), (2,2)]⟩,
  ⟨(46519/2400), [(3,2), (7,5), (8,6), (9,7), (5,4), (11,9)]⟩,
  ⟨(205947/10400), [(7,5), (8,6), (9,7), (10,8), (2,2), (6,5)]⟩,
  ⟨(340091/16800), [(3,2), (8,6), (4,3), (10,8), (13,11), (6,5)]⟩,
  ⟨(315207/15200), [(8,6), (9,7), (1,1), (5,4), (2,2), (6,5), (7,6)]⟩,
  ⟨(118637/5600), [(9,7), (12,10), (5,4), (20,19), (6,5), (7,6)]⟩,
  ⟨(51901/2400), [(4,3), (1,1), (5,4), (6,5), (7,6), (8,7)]⟩
]
private theorem ramseyMidpoint15Paths2_checked :
    ramseyCellCheck 33 (379/800) (563/80) (51901/2400) (⟨0, by decide⟩ : Fin 22) (12221/800)
      ramseyMidpoint15Paths2 = true := by decide +kernel

private def ramseyMidpoint15Paths3 : List (RamseyCell 22) := [
  ⟨(10549/480), [(4,3), (1,1), (5,4), (6,5), (2,2), (16,15), (3,3)]⟩,
  ⟨(123943/5600), [(4,3), (5,4), (6,5), (7,6), (9,8)]⟩,
  ⟨(2167/96), [(4,3), (5,4), (6,5), (7,6), (8,7), (3,3)]⟩,
  ⟨(55019/2400), [(4,3), (5,4), (1,1), (7,6), (9,8), (3,3)]⟩,
  ⟨(129249/5600), [(5,4), (1,1), (7,6), (10,9), (3,3), (4,4)]⟩,
  ⟨(63951/2720), [(5,4), (6,5), (7,6), (11,10), (18,18), (3,3), (4,4)]⟩,
  ⟨(6135/256), [(14,13), (13,12), (18,18), (21,22), (17,17), (3,3), (4,4)]⟩,
  ⟨(26911/1120), [(6,5), (9,8), (2,2), (3,3), (4,4)]⟩,
  ⟨(58723/2400), [(6,5), (10,9), (17,17), (2,2), (3,3), (4,4)]⟩,
  ⟨(159439/6400), [(6,5), (17,17), (20,21), (16,16), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(139861/5600), [(8,7), (1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(60997/2400), [(20,21), (16,16), (1,1), (2,2), (3,3), (4,4), (5,5)]⟩
]
private theorem ramseyMidpoint15Paths3_checked :
    ramseyCellCheck 33 (379/800) (563/80) (60997/2400) (⟨0, by decide⟩ : Fin 22) (51901/2400)
      ramseyMidpoint15Paths3 = true := by decide +kernel

private def ramseyMidpoint15Paths4 : List (RamseyCell 22) := [
  ⟨(165503/6400), [(19,20), (15,15), (14,14), (13,13), (12,12), (11,11), (7,7)]⟩,
  ⟨(63271/2400), [(1,1), (2,2), (3,3), (4,4), (8,8), (15,16)]⟩,
  ⟨(150473/5600), [(13,13), (12,12), (11,11), (10,10), (15,16), (18,20), (14,15)]⟩,
  ⟨(284779/10400), [(1,1), (2,2), (3,3), (7,7), (14,15), (20,23), (13,14)]⟩,
  ⟨(67009/2400), [(11,11), (10,10), (9,9), (14,15), (17,19), (13,14), (12,13), (16,18)]⟩,
  ⟨(4551/160), [(10,10), (9,9), (7,7), (13,14), (19,22), (12,13), (11,12), (15,17)]⟩,
  ⟨(23173/800), [(8,8), (13,14), (21,25), (12,13), (11,12), (10,11)]⟩,
  ⟨(71557/2400), [(2,2), (12,13), (15,17), (11,12), (10,11), (9,10), (8,9)]⟩,
  ⟨(29159/960), [(5,5), (11,12), (17,20), (10,11), (9,10), (8,9), (7,8)]⟩,
  ⟨(321401/10400), [(4,4), (14,16), (10,11), (9,10), (8,9), (7,8), (6,7)]⟩,
  ⟨(66251/2080), [(10,11), (13,15), (9,10), (8,9), (7,8), (6,7), (5,6)]⟩,
  ⟨(341109/10400), [(9,10), (12,14), (8,9), (7,8), (6,7), (5,6), (4,5)]⟩
]
private theorem ramseyMidpoint15Paths4_checked :
    ramseyCellCheck 33 (379/800) (563/80) (341109/10400) (⟨0, by decide⟩ : Fin 22) (60997/2400)
      ramseyMidpoint15Paths4 = true := by decide +kernel

private def ramseyMidpoint15Paths5 : List (RamseyCell 22) := [
  ⟨33, [(8,9), (14,17), (7,8), (6,7), (10,12), (4,5), (3,4)]⟩
]
private theorem ramseyMidpoint15Paths5_checked :
    ramseyCellCheck 33 (379/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (341109/10400)
      ramseyMidpoint15Paths5 = true := by decide +kernel

private def ramseyMidpoint15Join0 := ramseyMidpoint15Paths0 ++ ramseyMidpoint15Paths1
private theorem ramseyMidpoint15Join0_checked :
    ramseyCellCheck 33 (379/800) (563/80) (12221/800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint15Join0 = true := ramseyCellCheck_append ramseyMidpoint15Paths0_checked ramseyMidpoint15Paths1_checked

private def ramseyMidpoint15Join1 := ramseyMidpoint15Paths2 ++ ramseyMidpoint15Paths3
private theorem ramseyMidpoint15Join1_checked :
    ramseyCellCheck 33 (379/800) (563/80) (60997/2400) (⟨0, by decide⟩ : Fin 22) (12221/800)
      ramseyMidpoint15Join1 = true := ramseyCellCheck_append ramseyMidpoint15Paths2_checked ramseyMidpoint15Paths3_checked

private def ramseyMidpoint15Join2 := ramseyMidpoint15Paths4 ++ ramseyMidpoint15Paths5
private theorem ramseyMidpoint15Join2_checked :
    ramseyCellCheck 33 (379/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (60997/2400)
      ramseyMidpoint15Join2 = true := ramseyCellCheck_append ramseyMidpoint15Paths4_checked ramseyMidpoint15Paths5_checked

private def ramseyMidpoint15Join3 := ramseyMidpoint15Join0 ++ ramseyMidpoint15Join1
private theorem ramseyMidpoint15Join3_checked :
    ramseyCellCheck 33 (379/800) (563/80) (60997/2400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint15Join3 = true := ramseyCellCheck_append ramseyMidpoint15Join0_checked ramseyMidpoint15Join1_checked

private def ramseyMidpoint15Join4 := ramseyMidpoint15Join3 ++ ramseyMidpoint15Join2
private theorem ramseyMidpoint15Join4_checked :
    ramseyCellCheck 33 (379/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint15Join4 = true := ramseyCellCheck_append ramseyMidpoint15Join3_checked ramseyMidpoint15Join2_checked

private theorem ramseyMidpoint15 : ramseyMaxGap 33 22 (379/800) ≤ (563/80) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint15Join4_checked
  have h := ramseyBound_of_numericCover 33 (379/800) (563/80) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

theorem ramseySlab15 :
    ∀ u ∈ Set.Icc ((93/200) : ℝ) (193/400), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (93/200) (193/400)
  convert ramseyMidpoint15 using 1 <;> norm_num

private def ramseyMidpoint16Paths0 : List (RamseyCell 22) := [
  ⟨(2167/3200), [(11,2), (7,1), (21,7), (13,3), (6,1), (5,1), (9,2), (3,1)]⟩,
  ⟨(14159/10400), [(7,1), (10,2), (6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(10489/5600), [(10,2), (6,1), (12,3), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(17401/7200), [(18,6), (14,4), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(15991/5600), [(9,2), (5,1), (11,3), (4,1), (3,1), (10,3), (12,4)]⟩,
  ⟨(6919/2080), [(5,1), (13,4), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(21493/5600), [(13,4), (8,2), (4,1), (10,3), (3,1), (2,1), (1,1)]⟩,
  ⟨(31549/7200), [(8,2), (16,6), (12,4), (3,1), (2,1), (1,1)]⟩,
  ⟨(5399/1120), [(10,3), (7,2), (3,1), (9,3), (2,1), (1,1)]⟩,
  ⟨(56741/10400), [(4,1), (7,2), (15,6), (3,1), (6,2), (2,1), (1,1)]⟩,
  ⟨(96317/16800), [(4,1), (9,3), (6,2), (2,1), (8,3), (1,1)]⟩,
  ⟨(43801/7200), [(15,6), (13,5), (16,7), (20,10), (2,1), (5,2), (1,1)]⟩
]
private theorem ramseyMidpoint16Paths0_checked :
    ramseyCellCheck 33 (393/800) (563/80) (43801/7200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint16Paths0 = true := by decide +kernel

private def ramseyMidpoint16Paths1 : List (RamseyCell 22) := [
  ⟨(89567/13600), [(11,4), (20,10), (21,11), (8,3), (5,2), (1,1), (7,3)]⟩,
  ⟨(37999/5600), [(20,10), (21,11), (3,1), (8,3), (5,2), (1,1), (7,3)]⟩,
  ⟨(20521/2720), [(14,6), (6,2), (12,5), (15,7), (19,10), (5,2), (13,6), (7,3), (4,2)]⟩,
  ⟨(43501/5600), [(6,2), (19,10), (20,11), (2,1), (7,3), (4,2)]⟩,
  ⟨(17479/2080), [(10,4), (20,11), (16,8), (13,6), (5,2), (11,5), (14,7), (18,10), (12,6)]⟩,
  ⟨(50089/5600), [(13,6), (17,9), (11,5), (18,10), (19,11), (4,2), (6,3)]⟩,
  ⟨(25801/2720), [(3,1), (11,5), (5,2), (2,1), (12,6), (4,2), (8,4), (17,10)]⟩,
  ⟨(55591/5600), [(9,4), (12,6), (16,9), (4,2), (17,10), (18,11), (3,2)]⟩,
  ⟨(142367/13600), [(7,3), (16,9), (17,10), (4,2), (1,1), (11,6), (3,2)]⟩,
  ⟨(26371/2400), [(16,9), (17,10), (10,5), (8,4), (11,6), (15,9), (9,5)]⟩,
  ⟨(64399/5600), [(18,11), (20,13), (2,1), (6,3), (15,9), (16,10), (3,2)]⟩,
  ⟨(9611/800), [(14,8), (8,4), (15,9), (16,10), (9,5), (7,4), (5,3)]⟩
]
private theorem ramseyMidpoint16Paths1_checked :
    ramseyCellCheck 33 (393/800) (563/80) (9611/800) (⟨0, by decide⟩ : Fin 22) (43801/7200)
      ramseyMidpoint16Paths1 = true := by decide +kernel

private def ramseyMidpoint16Paths2 : List (RamseyCell 22) := [
  ⟨(72097/5600), [(11,6), (16,10), (17,11), (19,13), (13,8), (10,6), (14,9), (15,10)]⟩,
  ⟨(6407/480), [(4,2), (13,8), (14,9), (15,10), (11,7), (8,5)]⟩,
  ⟨(11183/800), [(9,5), (13,8), (14,9), (7,4), (5,3), (8,5), (12,8), (6,4)]⟩,
  ⟨(83101/5600), [(2,1), (15,10), (17,12), (11,7), (8,5), (12,8), (13,9), (14,10)]⟩,
  ⟨(36751/2400), [(2,1), (11,7), (12,8), (13,9), (14,10), (16,12), (4,3)]⟩,
  ⟨(2551/160), [(11,7), (12,8), (5,3), (3,2), (6,4), (10,7), (4,3)]⟩,
  ⟨(174269/10400), [(13,9), (15,11), (9,6), (6,4), (10,7), (11,8), (4,3), (2,2)]⟩,
  ⟨(126509/7200), [(5,3), (9,6), (10,7), (11,8), (12,9), (14,11), (8,6)]⟩,
  ⟨(43213/2400), [(10,7), (3,2), (1,1), (4,3), (8,6), (2,2)]⟩,
  ⟨(29723/1600), [(11,8), (13,10), (7,5), (4,3), (8,6), (9,7), (2,2)]⟩,
  ⟨(3619/192), [(3,2), (7,5), (1,1), (8,6), (9,7), (2,2)]⟩,
  ⟨(200669/10400), [(3,2), (7,5), (8,6), (9,7), (10,8), (12,10)]⟩
]
private theorem ramseyMidpoint16Paths2_checked :
    ramseyCellCheck 33 (393/800) (563/80) (200669/10400) (⟨0, by decide⟩ : Fin 22) (9611/800)
      ramseyMidpoint16Paths2 = true := by decide +kernel

private def ramseyMidpoint16Paths3 : List (RamseyCell 22) := [
  ⟨(95191/4800), [(7,5), (8,6), (9,7), (10,8), (5,4), (2,2), (6,5)]⟩,
  ⟨(210887/10400), [(3,2), (8,6), (9,7), (10,8), (5,4), (2,2), (6,5), (7,6)]⟩,
  ⟨(149401/7200), [(8,6), (9,7), (11,9), (5,4), (2,2), (6,5), (7,6)]⟩,
  ⟨(44221/2080), [(9,7), (4,3), (1,1), (5,4), (6,5), (7,6), (3,3)]⟩,
  ⟨(6259/288), [(4,3), (19,18), (18,17), (17,16), (16,15), (14,13)]⟩,
  ⟨(231323/10400), [(4,3), (5,4), (6,5), (2,2), (8,7), (3,3)]⟩,
  ⟨(163549/7200), [(4,3), (5,4), (6,5), (7,6), (9,8), (3,3)]⟩,
  ⟨(55567/2400), [(16,15), (15,14), (14,13), (12,11), (18,18), (3,3), (4,4)]⟩,
  ⟨(26519/1120), [(5,4), (19,19), (13,12), (18,18), (21,22), (17,17), (3,3), (4,4)]⟩,
  ⟨(2317/96), [(13,12), (11,10), (17,17), (2,2), (3,3), (4,4)]⟩,
  ⟨(138097/5600), [(9,8), (20,21), (16,16), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(60283/2400), [(7,6), (16,16), (1,1), (2,2), (3,3), (4,4), (5,5)]⟩
]
private theorem ramseyMidpoint16Paths3_checked :
    ramseyCellCheck 33 (393/800) (563/80) (60283/2400) (⟨0, by decide⟩ : Fin 22) (200669/10400)
      ramseyMidpoint16Paths3 = true := by decide +kernel

private def ramseyMidpoint16Paths4 : List (RamseyCell 22) := [
  ⟨(163711/6400), [(19,20), (15,15), (1,1), (2,2), (3,3), (4,4), (6,6)]⟩,
  ⟨(62641/2400), [(1,1), (13,13), (12,12), (11,11), (9,9), (15,16)]⟩,
  ⟨(149101/5600), [(13,13), (12,12), (11,11), (10,10), (7,7), (18,20), (14,15)]⟩,
  ⟨(282413/10400), [(12,12), (19,21), (21,24), (18,20), (14,15), (20,23), (13,14)]⟩,
  ⟨(465917/16800), [(11,11), (15,16), (9,9), (20,23), (17,19), (13,14), (19,22), (21,25)]⟩,
  ⟨(67921/2400), [(10,10), (9,9), (7,7), (13,14), (16,18), (12,13), (11,12), (15,17)]⟩,
  ⟨(23093/800), [(1,1), (19,22), (16,18), (12,13), (18,21), (11,12), (10,11), (14,16)]⟩,
  ⟨(306269/10400), [(7,7), (12,13), (20,24), (11,12), (10,11), (9,10), (8,9)]⟩,
  ⟨(316487/10400), [(4,4), (11,12), (14,16), (10,11), (9,10), (8,9), (7,8)]⟩,
  ⟨(74893/2400), [(14,16), (10,11), (13,15), (9,10), (8,9), (7,8), (6,7)]⟩,
  ⟨(152707/4800), [(13,15), (9,10), (15,18), (8,9), (7,8), (6,7), (5,6)]⟩,
  ⟨(336923/10400), [(9,10), (12,14), (8,9), (7,8), (6,7), (5,6), (4,5)]⟩
]
private theorem ramseyMidpoint16Paths4_checked :
    ramseyCellCheck 33 (393/800) (563/80) (336923/10400) (⟨0, by decide⟩ : Fin 22) (60283/2400)
      ramseyMidpoint16Paths4 = true := by decide +kernel

private def ramseyMidpoint16Paths5 : List (RamseyCell 22) := [
  ⟨33, [(8,9), (14,17), (7,8), (6,7), (13,16), (15,19), (9,11)]⟩
]
private theorem ramseyMidpoint16Paths5_checked :
    ramseyCellCheck 33 (393/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (336923/10400)
      ramseyMidpoint16Paths5 = true := by decide +kernel

private def ramseyMidpoint16Join0 := ramseyMidpoint16Paths0 ++ ramseyMidpoint16Paths1
private theorem ramseyMidpoint16Join0_checked :
    ramseyCellCheck 33 (393/800) (563/80) (9611/800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint16Join0 = true := ramseyCellCheck_append ramseyMidpoint16Paths0_checked ramseyMidpoint16Paths1_checked

private def ramseyMidpoint16Join1 := ramseyMidpoint16Paths2 ++ ramseyMidpoint16Paths3
private theorem ramseyMidpoint16Join1_checked :
    ramseyCellCheck 33 (393/800) (563/80) (60283/2400) (⟨0, by decide⟩ : Fin 22) (9611/800)
      ramseyMidpoint16Join1 = true := ramseyCellCheck_append ramseyMidpoint16Paths2_checked ramseyMidpoint16Paths3_checked

private def ramseyMidpoint16Join2 := ramseyMidpoint16Paths4 ++ ramseyMidpoint16Paths5
private theorem ramseyMidpoint16Join2_checked :
    ramseyCellCheck 33 (393/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (60283/2400)
      ramseyMidpoint16Join2 = true := ramseyCellCheck_append ramseyMidpoint16Paths4_checked ramseyMidpoint16Paths5_checked

private def ramseyMidpoint16Join3 := ramseyMidpoint16Join0 ++ ramseyMidpoint16Join1
private theorem ramseyMidpoint16Join3_checked :
    ramseyCellCheck 33 (393/800) (563/80) (60283/2400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint16Join3 = true := ramseyCellCheck_append ramseyMidpoint16Join0_checked ramseyMidpoint16Join1_checked

private def ramseyMidpoint16Join4 := ramseyMidpoint16Join3 ++ ramseyMidpoint16Join2
private theorem ramseyMidpoint16Join4_checked :
    ramseyCellCheck 33 (393/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint16Join4 = true := ramseyCellCheck_append ramseyMidpoint16Join3_checked ramseyMidpoint16Join2_checked

private theorem ramseyMidpoint16 : ramseyMaxGap 33 22 (393/800) ≤ (563/80) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint16Join4_checked
  have h := ramseyBound_of_numericCover 33 (393/800) (563/80) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

theorem ramseySlab16 :
    ∀ u ∈ Set.Icc ((193/400) : ℝ) (1/2), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (193/400) (1/2)
  convert ramseyMidpoint16 using 1 <;> norm_num

private def ramseyMidpoint17Paths0 : List (RamseyCell 22) := [
  ⟨(343/800), [(11,2), (7,1), (19,6), (6,1), (5,1), (9,2), (3,1)]⟩,
  ⟨(8721/8800), [(7,1), (10,2), (6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(271/192), [(10,2), (6,1), (5,1), (4,1), (8,2), (2,1)]⟩,
  ⟨(2991/1600), [(6,1), (16,5), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(11659/4800), [(14,4), (9,2), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(1433/480), [(9,2), (17,6), (13,4), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(16543/4800), [(11,3), (8,2), (4,1), (3,1), (2,1), (6,2)]⟩,
  ⟨(9607/2400), [(8,2), (16,6), (12,4), (3,1), (2,1), (1,1)]⟩,
  ⟨(10669/2400), [(16,6), (10,3), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(12049/2400), [(10,3), (4,1), (7,2), (15,6), (11,4), (2,1), (1,1)]⟩,
  ⟨(13111/2400), [(7,2), (9,3), (6,2), (2,1), (1,1)]⟩,
  ⟨(14491/2400), [(7,2), (9,3), (3,1), (6,2), (14,6), (10,4), (1,1)]⟩
]
private theorem ramseyMidpoint17Paths0_checked :
    ramseyCellCheck 33 (407/800) (563/80) (14491/2400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint17Paths0 = true := by decide +kernel

private def ramseyMidpoint17Paths1 : List (RamseyCell 22) := [
  ⟨(9211/1440), [(20,10), (21,11), (6,2), (8,3), (5,2), (1,1)]⟩,
  ⟨(9671/1440), [(21,11), (17,8), (3,1), (8,3), (5,2), (1,1), (7,3)]⟩,
  ⟨(97931/13600), [(14,6), (6,2), (8,3), (19,10), (20,11), (21,12), (9,4)]⟩,
  ⟨(55681/7200), [(12,5), (15,7), (20,11), (16,8), (5,2), (7,3), (4,2)]⟩,
  ⟨(111769/13600), [(8,3), (13,6), (5,2), (7,3), (18,10), (19,11), (12,6)]⟩,
  ⟨(56319/6400), [(13,6), (17,9), (18,10), (19,11), (12,6), (10,5)]⟩,
  ⟨(53239/5600), [(11,5), (5,2), (7,3), (12,6), (16,9), (13,7), (17,10), (18,11)]⟩,
  ⟨(23869/2400), [(9,4), (12,6), (16,9), (17,10), (18,11), (14,8), (11,6)]⟩,
  ⟨(58937/5600), [(5,2), (16,9), (17,10), (2,1), (4,2), (6,3), (11,6), (15,9), (3,2)]⟩,
  ⟨(26311/2400), [(17,10), (13,7), (2,1), (8,4), (11,6), (15,9), (9,5), (3,2)]⟩,
  ⟨(12927/1120), [(10,5), (14,8), (8,4), (15,9), (16,10), (1,1), (3,2)]⟩,
  ⟨(28753/2400), [(14,8), (15,9), (16,10), (12,7), (1,1), (7,4), (5,3)]⟩
]
private theorem ramseyMidpoint17Paths1_checked :
    ramseyCellCheck 33 (407/800) (563/80) (28753/2400) (⟨0, by decide⟩ : Fin 22) (14491/2400)
      ramseyMidpoint17Paths1 = true := by decide +kernel

private def ramseyMidpoint17Paths2 : List (RamseyCell 22) := [
  ⟨(70333/5600), [(2,1), (4,2), (9,5), (13,8), (7,4), (14,9), (15,10)]⟩,
  ⟨(6239/480), [(6,3), (9,5), (13,8), (14,9), (15,10), (11,7)]⟩,
  ⟨(76031/5600), [(6,3), (13,8), (14,9), (7,4), (1,1), (3,2), (8,5), (12,8)]⟩,
  ⟨(33637/2400), [(4,2), (14,9), (15,10), (21,16), (5,3), (8,5), (12,8), (6,4)]⟩,
  ⟨(81729/5600), [(2,1), (7,4), (11,7), (5,3), (12,8), (13,9), (6,4)]⟩,
  ⟨(36079/2400), [(7,4), (11,7), (12,8), (13,9), (9,6), (16,12), (4,3)]⟩,
  ⟨(89197/5600), [(11,7), (12,8), (5,3), (3,2), (1,1), (6,4), (10,7), (4,3)]⟩,
  ⟨(18561/1120), [(5,3), (9,6), (6,4), (10,7), (11,8), (4,3), (2,2)]⟩,
  ⟨(40963/2400), [(5,3), (9,6), (10,7), (11,8), (20,17), (18,15), (2,2)]⟩,
  ⟨(42079/2400), [(9,6), (10,7), (11,8), (12,9), (15,12), (8,6), (2,2)]⟩,
  ⟨(8681/480), [(20,17), (19,16), (17,14), (1,1), (4,3), (8,6), (2,2)]⟩,
  ⟨(17591/960), [(11,8), (3,2), (7,5), (1,1), (8,6), (9,7), (2,2)]⟩
]
private theorem ramseyMidpoint17Paths2_checked :
    ramseyCellCheck 33 (407/800) (563/80) (17591/960) (⟨0, by decide⟩ : Fin 22) (28753/2400)
      ramseyMidpoint17Paths2 = true := by decide +kernel

private def ramseyMidpoint17Paths3 : List (RamseyCell 22) := [
  ⟨(1207/64), [(3,2), (7,5), (1,1), (8,6), (9,7), (2,2)]⟩,
  ⟨(92839/4800), [(3,2), (7,5), (8,6), (9,7), (10,8), (12,10), (6,5)]⟩,
  ⟨(31803/1600), [(7,5), (8,6), (4,3), (10,8), (5,4), (2,2), (6,5)]⟩,
  ⟨(97723/4800), [(8,6), (9,7), (11,9), (5,4), (2,2), (6,5), (7,6)]⟩,
  ⟨(43311/2080), [(16,14), (10,8), (1,1), (5,4), (19,18), (6,5), (7,6)]⟩,
  ⟨(119239/5600), [(10,8), (4,3), (1,1), (5,4), (6,5), (7,6), (8,7)]⟩,
  ⟨(329371/15200), [(4,3), (1,1), (5,4), (6,5), (2,2), (15,14), (3,3)]⟩,
  ⟨(227137/10400), [(4,3), (5,4), (6,5), (7,6), (9,8)]⟩,
  ⟨(124937/5600), [(4,3), (5,4), (6,5), (7,6), (9,8), (3,3)]⟩,
  ⟨(10937/480), [(4,3), (5,4), (1,1), (14,13), (12,11), (18,18), (3,3)]⟩,
  ⟨(237719/10400), [(5,4), (1,1), (8,7), (21,22), (3,3), (4,4)]⟩,
  ⟨(26127/1120), [(5,4), (6,5), (12,11), (21,22), (17,17), (3,3), (4,4)]⟩
]
private theorem ramseyMidpoint17Paths3_checked :
    ramseyCellCheck 33 (407/800) (563/80) (26127/1120) (⟨0, by decide⟩ : Fin 22) (17591/960)
      ramseyMidpoint17Paths3 = true := by decide +kernel

private def ramseyMidpoint17Paths4 : List (RamseyCell 22) := [
  ⟨(57127/2400), [(13,12), (11,10), (17,17), (20,21), (16,16), (3,3), (4,4)]⟩,
  ⟨(248301/10400), [(7,6), (20,21), (2,2), (3,3), (4,4)]⟩,
  ⟨(136333/5600), [(11,10), (20,21), (16,16), (2,2), (3,3), (4,4)]⟩,
  ⟨(59569/2400), [(10,9), (16,16), (19,20), (15,15), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(142031/5600), [(19,20), (15,15), (1,1), (2,2), (3,3), (4,4), (6,6)]⟩,
  ⟨(62011/2400), [(18,19), (14,14), (13,13), (12,12), (11,11), (9,9), (15,16)]⟩,
  ⟨(147729/5600), [(1,1), (12,12), (19,21), (21,24), (18,20), (14,15)]⟩,
  ⟨(408571/15200), [(12,12), (11,11), (10,10), (8,8), (14,15), (17,19), (13,14)]⟩,
  ⟨(131911/4800), [(11,11), (18,20), (20,23), (17,19), (13,14), (19,22), (12,13)]⟩,
  ⟨(67291/2400), [(1,1), (3,3), (13,14), (16,18), (12,13), (11,12)]⟩,
  ⟨(434971/15200), [(1,1), (7,7), (16,18), (12,13), (18,21), (11,12), (10,11), (17,20)]⟩,
  ⟨(28151/960), [(2,2), (18,21), (15,17), (11,12), (10,11), (9,10), (13,15)]⟩
]
private theorem ramseyMidpoint17Paths4_checked :
    ramseyCellCheck 33 (407/800) (563/80) (28151/960) (⟨0, by decide⟩ : Fin 22) (26127/1120)
      ramseyMidpoint17Paths4 = true := by decide +kernel

private def ramseyMidpoint17Paths5 : List (RamseyCell 22) := [
  ⟨(311573/10400), [(5,5), (11,12), (19,23), (10,11), (9,10), (8,9), (7,8)]⟩,
  ⟨(24301/800), [(5,5), (14,16), (10,11), (16,19), (9,10), (8,9), (7,8)]⟩,
  ⟨(64431/2080), [(1,1), (10,11), (18,22), (9,10), (8,9), (7,8), (6,7)]⟩,
  ⟨(5023/160), [(13,15), (9,10), (21,27), (8,9), (7,8), (11,13), (5,6)]⟩,
  ⟨(332737/10400), [(9,10), (17,21), (8,9), (7,8), (6,7), (5,6), (4,5)]⟩,
  ⟨(25929/800), [(12,14), (8,9), (20,26), (7,8), (6,7), (10,12), (4,5)]⟩,
  ⟨(290167/8800), [(8,9), (11,13), (7,8), (6,7), (5,6), (4,5), (3,4)]⟩,
  ⟨33, [(16,20), (7,8), (6,7), (5,6), (4,5), (3,4)]⟩
]
private theorem ramseyMidpoint17Paths5_checked :
    ramseyCellCheck 33 (407/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (28151/960)
      ramseyMidpoint17Paths5 = true := by decide +kernel

private def ramseyMidpoint17Join0 := ramseyMidpoint17Paths0 ++ ramseyMidpoint17Paths1
private theorem ramseyMidpoint17Join0_checked :
    ramseyCellCheck 33 (407/800) (563/80) (28753/2400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint17Join0 = true := ramseyCellCheck_append ramseyMidpoint17Paths0_checked ramseyMidpoint17Paths1_checked

private def ramseyMidpoint17Join1 := ramseyMidpoint17Paths2 ++ ramseyMidpoint17Paths3
private theorem ramseyMidpoint17Join1_checked :
    ramseyCellCheck 33 (407/800) (563/80) (26127/1120) (⟨0, by decide⟩ : Fin 22) (28753/2400)
      ramseyMidpoint17Join1 = true := ramseyCellCheck_append ramseyMidpoint17Paths2_checked ramseyMidpoint17Paths3_checked

private def ramseyMidpoint17Join2 := ramseyMidpoint17Paths4 ++ ramseyMidpoint17Paths5
private theorem ramseyMidpoint17Join2_checked :
    ramseyCellCheck 33 (407/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (26127/1120)
      ramseyMidpoint17Join2 = true := ramseyCellCheck_append ramseyMidpoint17Paths4_checked ramseyMidpoint17Paths5_checked

private def ramseyMidpoint17Join3 := ramseyMidpoint17Join0 ++ ramseyMidpoint17Join1
private theorem ramseyMidpoint17Join3_checked :
    ramseyCellCheck 33 (407/800) (563/80) (26127/1120) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint17Join3 = true := ramseyCellCheck_append ramseyMidpoint17Join0_checked ramseyMidpoint17Join1_checked

private def ramseyMidpoint17Join4 := ramseyMidpoint17Join3 ++ ramseyMidpoint17Join2
private theorem ramseyMidpoint17Join4_checked :
    ramseyCellCheck 33 (407/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint17Join4 = true := ramseyCellCheck_append ramseyMidpoint17Join3_checked ramseyMidpoint17Join2_checked

private theorem ramseyMidpoint17 : ramseyMaxGap 33 22 (407/800) ≤ (563/80) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint17Join4_checked
  have h := ramseyBound_of_numericCover 33 (407/800) (563/80) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

theorem ramseySlab17 :
    ∀ u ∈ Set.Icc ((1/2) : ℝ) (207/400), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (1/2) (207/400)
  convert ramseyMidpoint17 using 1 <;> norm_num

private def ramseyMidpoint18Paths0 : List (RamseyCell 22) := [
  ⟨(1231/2400), [(11,2), (19,6), (17,5), (6,1), (5,1), (4,1), (3,1)]⟩,
  ⟨(5393/5600), [(13,3), (10,2), (6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(3529/2400), [(10,2), (6,1), (12,3), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(11287/5600), [(12,3), (9,2), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(6283/2400), [(9,2), (17,6), (15,5), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(17181/5600), [(11,3), (8,2), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(8809/2400), [(5,1), (8,2), (16,6), (14,5), (3,1), (2,1), (1,1)]⟩,
  ⟨(9577/2400), [(8,2), (10,3), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(6527/1440), [(20,9), (12,4), (7,2), (3,1), (9,3), (2,1), (1,1)]⟩,
  ⟨(12103/2400), [(4,1), (15,6), (9,3), (6,2), (2,1), (1,1)]⟩,
  ⟨(40213/7200), [(4,1), (19,9), (11,4), (6,2), (2,1), (8,3), (1,1)]⟩,
  ⟨(43879/7200), [(16,7), (21,11), (14,6), (8,3), (5,2), (1,1)]⟩
]
private theorem ramseyMidpoint18Paths0_checked :
    ramseyCellCheck 33 (421/800) (563/80) (43879/7200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint18Paths0 = true := by decide +kernel

private def ramseyMidpoint18Paths1 : List (RamseyCell 22) := [
  ⟨(58903/8800), [(9,3), (17,8), (14,6), (3,1), (18,9), (10,4), (5,2), (1,1), (7,3)]⟩,
  ⟨(3431/480), [(18,9), (19,10), (20,11), (13,6), (7,3), (4,2)]⟩,
  ⟨(43581/5600), [(12,5), (10,4), (16,8), (13,6), (5,2), (7,3), (1,1), (4,2)]⟩,
  ⟨(39643/4800), [(16,8), (13,6), (17,9), (18,10), (19,11), (12,6), (10,5)]⟩,
  ⟨(41599/4800), [(3,1), (11,5), (9,4), (20,12), (12,6), (1,1), (6,3)]⟩,
  ⟨(28943/3200), [(14,7), (9,4), (12,6), (16,9), (4,2), (8,4)]⟩,
  ⟨(9167/960), [(3,1), (9,4), (12,6), (16,9), (17,10), (18,11), (14,8)]⟩,
  ⟨(56781/5600), [(9,4), (16,9), (17,10), (10,5), (4,2), (6,3), (11,6), (15,9)]⟩,
  ⟨(110913/10400), [(17,10), (13,7), (2,1), (8,4), (11,6), (15,9), (16,10), (9,5)]⟩,
  ⟨(2507/224), [(10,5), (14,8), (8,4), (15,9), (16,10), (9,5), (3,2)]⟩,
  ⟨(121859/10400), [(14,8), (15,9), (16,10), (12,7), (1,1), (3,2)]⟩,
  ⟨(68569/5600), [(8,4), (2,1), (4,2), (9,5), (13,8), (7,4), (14,9), (15,10)]⟩
]
private theorem ramseyMidpoint18Paths1_checked :
    ramseyCellCheck 33 (421/800) (563/80) (68569/5600) (⟨0, by decide⟩ : Fin 22) (43879/7200)
      ramseyMidpoint18Paths1 = true := by decide +kernel

private def ramseyMidpoint18Paths2 : List (RamseyCell 22) := [
  ⟨(26561/2080), [(6,3), (9,5), (13,8), (14,9), (15,10), (11,7)]⟩,
  ⟨(74463/5600), [(6,3), (13,8), (14,9), (7,4), (1,1), (3,2), (8,5), (12,8)]⟩,
  ⟨(143751/10400), [(9,5), (14,9), (15,10), (18,13), (5,3), (8,5), (12,8), (13,9)]⟩,
  ⟨(242369/16800), [(2,1), (7,4), (11,7), (5,3), (12,8), (13,9), (6,4)]⟩,
  ⟨(84461/5600), [(2,1), (11,7), (12,8), (13,9), (14,10), (17,13), (10,7)]⟩,
  ⟨(37933/2400), [(2,1), (12,8), (13,9), (5,3), (3,2), (6,4), (10,7), (4,3)]⟩,
  ⟨(44541/2720), [(5,3), (9,6), (3,2), (10,7), (11,8), (7,5), (13,10)]⟩,
  ⟨(40459/2400), [(5,3), (9,6), (10,7), (11,8), (12,9), (4,3), (2,2)]⟩,
  ⟨(152469/8800), [(9,6), (10,7), (11,8), (13,10), (4,3), (8,6), (2,2)]⟩,
  ⟨(17087/960), [(10,7), (6,4), (3,2), (1,1), (4,3), (8,6), (2,2)]⟩,
  ⟨(161731/8800), [(6,4), (3,2), (7,5), (4,3), (8,6), (9,7), (2,2)]⟩,
  ⟨(286451/15200), [(3,2), (7,5), (8,6), (9,7), (10,8), (2,2)]⟩
]
private theorem ramseyMidpoint18Paths2_checked :
    ramseyCellCheck 33 (421/800) (563/80) (286451/15200) (⟨0, by decide⟩ : Fin 22) (68569/5600)
      ramseyMidpoint18Paths2 = true := by decide +kernel

private def ramseyMidpoint18Paths3 : List (RamseyCell 22) := [
  ⟨(170993/8800), [(3,2), (7,5), (19,17), (18,16), (17,15), (11,9), (2,2), (6,5)]⟩,
  ⟨(302449/15200), [(7,5), (8,6), (9,7), (10,8), (5,4), (2,2), (6,5)]⟩,
  ⟨(277733/13600), [(8,6), (16,14), (10,8), (1,1), (5,4), (2,2), (6,5), (7,6)]⟩,
  ⟨(116887/5600), [(9,7), (4,3), (1,1), (5,4), (6,5), (7,6)]⟩,
  ⟨(51277/2400), [(11,9), (4,3), (1,1), (5,4), (6,5), (7,6), (8,7)]⟩,
  ⟨(292047/13600), [(4,3), (1,1), (6,5), (7,6), (9,8)]⟩,
  ⟨(122781/5600), [(4,3), (5,4), (6,5), (2,2), (8,7), (3,3)]⟩,
  ⟨(53803/2400), [(4,3), (5,4), (6,5), (7,6), (10,9), (3,3)]⟩,
  ⟨(306361/13600), [(5,4), (6,5), (8,7), (21,22), (3,3)]⟩,
  ⟨(146927/6400), [(15,14), (14,13), (13,12), (10,9), (17,17), (3,3), (16,16)]⟩,
  ⟨(56329/2400), [(14,13), (13,12), (12,11), (17,17), (20,21), (16,16), (3,3), (4,4)]⟩,
  ⟨(208041/8800), [(5,4), (7,6), (20,21), (2,2), (3,3), (4,4)]⟩
]
private theorem ramseyMidpoint18Paths3_checked :
    ramseyCellCheck 33 (421/800) (563/80) (208041/8800) (⟨0, by decide⟩ : Fin 22) (286451/15200)
      ramseyMidpoint18Paths3 = true := by decide +kernel

private def ramseyMidpoint18Paths4 : List (RamseyCell 22) := [
  ⟨(115747/4800), [(12,11), (8,7), (16,16), (19,20), (2,2), (3,3), (4,4)]⟩,
  ⟨(217303/8800), [(7,6), (16,16), (19,20), (15,15), (14,14), (3,3), (4,4), (5,5)]⟩,
  ⟨(120799/4800), [(15,15), (18,19), (1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(45313/1760), [(14,14), (13,13), (12,12), (19,21), (21,24), (18,20)]⟩,
  ⟨(125851/4800), [(13,13), (12,12), (11,11), (10,10), (6,6), (14,15), (17,19)]⟩,
  ⟨(42759/1600), [(12,12), (11,11), (18,20), (20,23), (17,19), (13,14), (19,22)]⟩,
  ⟨(130903/4800), [(11,11), (10,10), (9,9), (6,6), (13,14), (21,25), (12,13)]⟩,
  ⟨(22253/800), [(10,10), (17,19), (19,22), (16,18), (12,13), (11,12)]⟩,
  ⟨(45399/1600), [(9,9), (8,8), (5,5), (12,13), (20,24), (11,12), (10,11)]⟩,
  ⟨(209857/7200), [(1,1), (5,5), (15,17), (11,12), (17,20), (10,11), (9,10), (13,15)]⟩,
  ⟨(23937/800), [(5,5), (17,20), (14,16), (10,11), (9,10), (8,9), (7,8)]⟩,
  ⟨(63521/2080), [(3,3), (10,11), (18,22), (9,10), (8,9), (7,8), (6,7)]⟩
]
private theorem ramseyMidpoint18Paths4_checked :
    ramseyCellCheck 33 (421/800) (563/80) (63521/2080) (⟨0, by decide⟩ : Fin 22) (208041/8800)
      ramseyMidpoint18Paths4 = true := by decide +kernel

private def ramseyMidpoint18Paths5 : List (RamseyCell 22) := [
  ⟨(24779/800), [(3,3), (13,15), (9,10), (8,9), (7,8), (6,7)]⟩,
  ⟨(328551/10400), [(2,2), (9,10), (17,21), (8,9), (7,8), (6,7), (5,6)]⟩,
  ⟨(25621/800), [(2,2), (12,14), (8,9), (7,8), (6,7), (5,6), (4,5)]⟩,
  ⟨(15581/480), [(20,26), (18,23), (7,8), (6,7), (5,6), (4,5)]⟩,
  ⟨(184299/5600), [(14,17), (11,13), (7,8), (6,7), (5,6), (4,5), (3,4)]⟩,
  ⟨33, [(11,13), (7,8), (6,7), (5,6), (4,5), (3,4)]⟩
]
private theorem ramseyMidpoint18Paths5_checked :
    ramseyCellCheck 33 (421/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (63521/2080)
      ramseyMidpoint18Paths5 = true := by decide +kernel

private def ramseyMidpoint18Join0 := ramseyMidpoint18Paths0 ++ ramseyMidpoint18Paths1
private theorem ramseyMidpoint18Join0_checked :
    ramseyCellCheck 33 (421/800) (563/80) (68569/5600) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint18Join0 = true := ramseyCellCheck_append ramseyMidpoint18Paths0_checked ramseyMidpoint18Paths1_checked

private def ramseyMidpoint18Join1 := ramseyMidpoint18Paths2 ++ ramseyMidpoint18Paths3
private theorem ramseyMidpoint18Join1_checked :
    ramseyCellCheck 33 (421/800) (563/80) (208041/8800) (⟨0, by decide⟩ : Fin 22) (68569/5600)
      ramseyMidpoint18Join1 = true := ramseyCellCheck_append ramseyMidpoint18Paths2_checked ramseyMidpoint18Paths3_checked

private def ramseyMidpoint18Join2 := ramseyMidpoint18Paths4 ++ ramseyMidpoint18Paths5
private theorem ramseyMidpoint18Join2_checked :
    ramseyCellCheck 33 (421/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (208041/8800)
      ramseyMidpoint18Join2 = true := ramseyCellCheck_append ramseyMidpoint18Paths4_checked ramseyMidpoint18Paths5_checked

private def ramseyMidpoint18Join3 := ramseyMidpoint18Join0 ++ ramseyMidpoint18Join1
private theorem ramseyMidpoint18Join3_checked :
    ramseyCellCheck 33 (421/800) (563/80) (208041/8800) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint18Join3 = true := ramseyCellCheck_append ramseyMidpoint18Join0_checked ramseyMidpoint18Join1_checked

private def ramseyMidpoint18Join4 := ramseyMidpoint18Join3 ++ ramseyMidpoint18Join2
private theorem ramseyMidpoint18Join4_checked :
    ramseyCellCheck 33 (421/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint18Join4 = true := ramseyCellCheck_append ramseyMidpoint18Join3_checked ramseyMidpoint18Join2_checked

private theorem ramseyMidpoint18 : ramseyMaxGap 33 22 (421/800) ≤ (563/80) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint18Join4_checked
  have h := ramseyBound_of_numericCover 33 (421/800) (563/80) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

theorem ramseySlab18 :
    ∀ u ∈ Set.Icc ((207/400) : ℝ) (107/200), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (207/400) (107/200)
  convert ramseyMidpoint18 using 1 <;> norm_num
