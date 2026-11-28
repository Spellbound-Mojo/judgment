"""Generated from axiom_tables.py and elementary_reference.txt by generate_model_reference.py."""

def model_names() -> List[String]:
    return ["sin", "cos", "tan", "cot", "sec", "csc", "sinh", "cosh", "tanh", "coth", "sech", "csch", "arcsin", "arccos", "arctan", "arccot", "arcsec", "arccsc", "arcsinh", "arccosh", "arctanh", "arccoth", "arcsech", "arccsch"]

def model_rows() -> List[List[Int]]:
    return [
        [0, 0, 9, 10, 1, 1, 1, 1, 0],  # sin
        [0, 0, 7, 7, 1, 1, 1, 1, 0],  # cos
        [0, 0, 5, 6, 5, 5, 6, 6, 0],  # tan
        [0, 0, 6, 5, 6, 6, 5, 5, 0],  # cot
        [0, 0, 2, 2, 2, 2, 2, 2, 0],  # sec
        [0, 0, 2, 2, 2, 2, 2, 2, 0],  # csc
        [7, 8, 0, 0, 1, 1, 1, 1, 0],  # sinh
        [7, 7, 0, 0, 1, 1, 1, 1, 0],  # cosh
        [3, 4, 0, 0, 3, 4, 4, 3, 0],  # tanh
        [3, 4, 0, 0, 3, 4, 4, 3, 0],  # coth
        [2, 2, 0, 0, 2, 2, 2, 2, 0],  # sech
        [2, 2, 0, 0, 2, 2, 2, 2, 0],  # csch
        [10, 9, 9, 10, 9, 9, 10, 10, 1],  # arcsin
        [9, 10, 10, 9, 10, 10, 9, 9, 1],  # arccos
        [11, 12, 11, 12, 11, 12, 12, 11, 0],  # arctan
        [2, 2, 2, 2, 2, 2, 2, 2, 2],  # arccot
        [11, 11, 11, 11, 11, 11, 11, 11, 11],  # arcsec
        [2, 2, 2, 2, 2, 2, 2, 2, 2],  # arccsc
        [7, 8, 7, 8, 7, 8, 8, 7, 1],  # arcsinh
        [7, 7, 7, 7, 7, 7, 7, 7, 7],  # arccosh
        [14, 13, 13, 14, 13, 13, 14, 14, 0],  # arctanh
        [2, 2, 2, 2, 2, 2, 2, 2, 2],  # arccoth
        [13, 13, 14, 13, 14, 14, 13, 13, 0],  # arcsech
        [2, 2, 2, 2, 2, 2, 2, 2, 2],  # arccsch
    ]

def model_add_codes() -> List[List[Int]]:
    return [
        [2, 2, 4, 1, 0],
        [2, 2, 4, 1, 0],
        [3, 3, 5, 0, 0],
        [1, 1, 0, 0, 0],
        [0, 0, 0, 0, 0],
    ]

def model_multiply_codes() -> List[List[Int]]:
    return [
        [2, 2, 0, 0, 0],
        [2, 2, 3, 1, 0],
        [0, 3, 3, 1, 0],
        [0, 1, 1, 1, 0],
        [0, 0, 0, 0, 0],
    ]

def model_power_codes() -> List[List[List[Int]]]:
    return [
        [[1, 2, 2, 0], [1, 2, 2, 0], [1, 2, 2, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
        [[4, 4, 4, 4], [2, 3, 1, 0], [2, 3, 1, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
        [[4, 4, 4, 4], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
        [[2, 5, 1, 0], [2, 1, 1, 0], [2, 1, 1, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
        [[2, 5, 1, 0], [2, 1, 1, 0], [2, 3, 3, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
        [[2, 1, 1, 0], [2, 1, 1, 0], [2, 1, 1, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
        [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
    ]

def model_exp_codes() -> List[Int]:
    return [2, 3, 1, 0]
