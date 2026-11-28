"""The production conversion driver's executable (P4.1): `pixi run convert-dag -- --out DIR [flags] ARTICLE...`.

See `judgment_store._convert_dag` for the flags and what a run does.
"""
from std.sys import argv, exit
from judgment_store._convert_dag import _convert_main


def main():
    var args = List[String]()
    for a in argv():
        args.append(String(a))
    var code = _convert_main(args)
    if code != 0:
        exit(code)
