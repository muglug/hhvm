"""Check the monthly builder allowance while the release workflow holds its concurrency lock."""

import json
import os
import subprocess
import sys
from datetime import datetime, timezone


MONTHLY_LIMIT = 5


def codebuild(*args):
    response = subprocess.check_output(
        ["aws", "codebuild", *args, "--output", "json"], text=True
    )
    return json.loads(response)


def main(project):
    # AWS lists builds newest first. Older builds cannot affect the decision.
    recent = codebuild(
        "list-builds-for-project", "--project-name", project,
        "--max-items", str(MONTHLY_LIMIT),
    )["ids"]
    now = datetime.now(timezone.utc)
    # At an account cutover, freeze the previous builder and carry over its starts.
    previous = json.loads(os.environ.get("RUNTIME_PRIOR_ATTEMPTS") or "{}")
    count = previous.get(now.strftime("%Y-%m"), 0)
    if type(count) is not int or not 0 <= count <= MONTHLY_LIMIT:
        sys.exit("Invalid count of attempts in the previous AWS account.")
    streams = json.loads(subprocess.check_output([
        "aws", "logs", "describe-log-streams", "--log-group-name", "/hhvm/runtime/attempts",
        "--log-stream-name-prefix", now.strftime("%Y-%m/"), "--max-items", str(MONTHLY_LIMIT),
        "--output", "json",
    ], text=True))
    count += len(streams["logStreams"])
    if recent:
        builds = codebuild("batch-get-builds", "--ids", *recent)["builds"]
        if {build["id"] for build in builds} != set(recent):
            sys.exit("Cannot verify the monthly allowance: incomplete CodeBuild history.")
        month_start = now.replace(day=1, hour=0, minute=0, second=0, microsecond=0)
        count += sum(datetime.fromisoformat(build["startTime"]) >= month_start for build in builds)
    if count >= MONTHLY_LIMIT:
        sys.exit(f"Monthly limit reached: {count} AWS builds already started this UTC month.")
    print(f"Starting build attempt {count + 1} of {MONTHLY_LIMIT} this UTC month.")


if __name__ == "__main__":
    main(sys.argv[1])
